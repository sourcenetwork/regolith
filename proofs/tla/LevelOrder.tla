---- MODULE LevelOrder ----
\* ===========================================================================
\* THE STORY, for a reader who has never seen the code
\* ===========================================================================
\* regolith keeps its data in files ("tables"), sorted into levels. New tables
\* land in level 0. Level 1 may hold a few hundred megabytes, level 2 ten times
\* that, and so on: each level has a "target". A background thread, a "worker",
\* keeps the levels in shape with "passes". A pass takes tables of one level and
\* merges them into the next: a pass on level 0 takes ALL of level 0 and
\* rewrites every table of level 1 its keys touch, which with keys spread
\* everywhere is all of level 1. A pass on a deeper level takes one table, and
\* rewrites the tables of the next level that hold its key range.
\*
\* When level 0 holds "Stop" tables, writes stop until a pass empties it. So
\* writes wait as long as one pass on level 0 takes, and that pass takes as long
\* as level 1 is big.
\*
\* WHAT WENT WRONG BEFORE. A worker always looked at level 0 first. Under steady
\* writes level 0 is always due again by the time a pass ends, so nothing ever
\* took a table out of level 1. Level 1 grew with every pass, each pass took
\* longer than the last, and writes waited longer and longer: 40 seconds, then
\* 75, with no end. And a second worker did not help: while the first merged
\* level 0, the second looked at level 0 too, found it taken, and went back to
\* sleep, with deeper levels waiting to be drained.
\*
\* THE RULE NOW, in three parts.
\*   1. A worker walks the levels from the top and runs the first pass it can.
\*      A level another worker is on does not end the walk: it goes on to the
\*      next one.
\*   2. In a level, any table that is free, with its tables below free too, will
\*      do. The engine takes the one that rewrites the least below.
\*   3. "Give as much as you take." A level that holds more than twice its
\*      target owes: each pass into it adds the bytes it brought to its debt, and
\*      each pass out of it pays the debt off. While it owes, no pass may bring
\*      it more. So level 0 waits until level 1 has handed on what the last pass
\*      brought, and no longer.
\*
\* Tiny example, one worker, a target of 1 for level 1 and a stop at 3 tables:
\*   level 0 = 3, level 1 = 0:  pass on level 0.   level 1 = 3, debt 3
\*   level 0 = 3, level 1 = 3:  over twice the target and in debt: level 0 waits,
\*                              pass on level 1.   level 1 = 2, debt 2
\*   level 0 = 3, level 1 = 2:  not over twice the target any more:
\*                              pass on level 0.   level 1 = 5, debt 3
\* Level 1 never passes twice its target plus one pass.
\*
\* WHY A DEBT, AND NOT "drain level 1 down to twice its target first". A database
\* can open with a level 1 far too big: an older release wrote it, or the options
\* changed. Draining all of that first would stop writes for as long as it takes,
\* minutes or hours. With the debt level 0 only ever waits for as much as it
\* brought in itself, or twice that, as the next paragraph says.
\*
\* THE OLD EXCESS GOES TOO. A level that keeps to the rule is back within twice
\* its target by the time it has handed on what a pass brought. One that has not
\* got there and owes nothing opened too big. It owes twice what a pass brings it
\* then, so that it is smaller by one pass each time round, under writes that
\* never stop as well.
\*
\* WHAT THIS MODEL CHECKS, for every order the workers and the writes can take.
\*   LevelsBounded        a level never holds more than twice its target (or what
\*                        it opened with) plus the passes that can be on their way
\*                        into it at once. A table a pass out of it has paid for is
\*                        not counted: it leaves with that pass's install.
\*   NeverStuck           when something is due and no pass runs, a worker that
\*                        looks finds a pass to run: the debt never locks the
\*                        database.
\*   TopWaitBounded       level 0 waits for no more than twice what it brought in,
\*                        once per level below: never for all of the excess a
\*                        database opened with.
\*   OldExcessShrinks     a level 1 that opened too big holds less each time a
\*                        pass into it starts, until it is within the rule.
\*   NoIdleWorker         a worker never goes to sleep with a pass it could run.
\*
\* PROVED FOR EVERY SIZE in Lean, proofs/lean/Regolith/LevelOrder.lean:
\*   level_bounded        LevelsBounded for any target, any pass sizes, any number
\*                        of passes
\*   excess_shrinks       OldExcessShrinks for any sizes
\*   some_level_runs      NeverStuck for any number of levels
\*   and the REDs as counterexamples.
\*
\* THE ENGINE (src/engine/compaction.rs unless said otherwise).
\*   Flush        a flushed memtable joins level 0 (engine/flush.rs), only below
\*                the stop trigger (engine/stall_state.rs)
\*   Look         pick_and_run_level_compaction walks the levels; compact_level
\*                picks the table (compaction/pick.rs, `cheapest`), claims it with
\*                the tables below (compaction/claims.rs), then takes the debt on
\*                (compaction/debt.rs, `Debts::try_charge`). Two passes that get
\*                that far at once into a level over twice its target settle it on
\*                that one counter: the second gives its tables back (loom:
\*                engine/loom_model/debts.rs). A pass that is beaten to a table
\*                between its pick and its claim looks at the level again
\*                (compact_level gives None). So here a Look is one step
\*   Pay          `Charge::settle`, called by perform_compaction_to in the
\*                section that installs its output, once that is in the manifest
\*   Finish       the end of that section, which publishes the new version
\*                (version_store.rs, `run`), and then the claims are dropped
\*   Held         `Debts::holds_back`, asked by compact_level
\*   Owes         `Debts::take_on`: once what the pass brings, or twice (`times`)
\*   debt         `Debts`, one counter of bytes per level
\*   busy         LiveSst::claimed on the tables of a pass
\*
\* THE DEFECTS, one per mode.
\*   "TopFirst"           no debt: level 0 goes whenever it is due (the engine
\*                        before this change)
\*   "StopAtBusy"         the walk ends at the first level that is due, free or
\*                        not (the engine before)
\*   "FirstTable"         only the first free table of a level is looked at, even
\*                        when the tables below it are taken (the engine before)
\*   "DrainFirst"         a level over twice its target holds the passes into it
\*                        back until it is down to that, debt or no debt
\*   "DebtAlone"          the debt holds passes back even when the level is no
\*                        longer over twice its target
\*   "LateDebt"           the debt is written down only after the pass has let go
\*                        of its tables
\*   "LatePayment"        a pass pays its own level's debt off only after its
\*                        output is installed: a pass into the level that looks in
\*                        between owes afresh, and the payment comes off that
\*   "EvenTrade"          a level that opened too big owes once what a pass brings,
\*                        and not twice
\*
\* WHAT THE MODEL LEAVES OUT, and why that loses nothing.
\*   - Bytes. A level 0 table brings one unit for each part of the key space, and
\*     a deeper pass moves one unit.
\*   - Which table a pass takes among those it may: any. The engine takes the
\*     cheapest one, which is one of them.
\*   - Overlap of a pass on level 0. Here it always touches all of level 1, the
\*     worst case and the common one. A pass that touches less leaves more for
\*     the others to do.
\*   - Deletion passes (compaction/deletion.rs), compact_range and ingests. Each
\*     brings a level bytes this rule does not hold back. A deletion pass is
\*     passed over by size passes up to a fixed count and discards more than it
\*     copies, and its bytes are owed like any other's (`Debts::charge`); the
\*     other two are asked for by a caller and hold the compaction gate alone.
\*   - A merge that writes more than it moves. The level owes what it really grew
\*     by, from just before the output is installed (`Charge::settle`).
\*   - A database whose stopped writes run the passes themselves, with no worker
\*     (`writers_relieve`): OwedStep.tla. This rule is off there. The walk ends at
\*     the first level that is due and nothing is held back, since such a write
\*     runs a bounded number of passes and needs the one on level 0. Its level 1
\*     is not bounded by what is checked here.
\*   - A pass that fails. It leaves its debt behind, so at most one pass too many
\*     runs below before the next one into that level.
\*   - The wake-up. An idle worker also looks once a second (WORKER_POLL_INTERVAL),
\*     here at any moment.
\*
\* CONFIGURATIONS.
\*   MC_LevelOrder_Green              one level with a target, two workers, the
\*                                    key space in two parts
\*   MC_LevelOrder_Green_Deep         two levels with targets: the debt passes
\*                                    down the chain
\*   MC_LevelOrder_Green_Oversized    a database that opens with a level 1 far
\*                                    too big
\*   MC_LevelOrder_Red_TopFirst       LevelsBounded fails
\*   MC_LevelOrder_Red_LateDebt       LevelsBounded fails
\*   MC_LevelOrder_Red_LatePayment    LevelsBounded fails
\*   MC_LevelOrder_Red_StopAtBusy     NoIdleWorker fails
\*   MC_LevelOrder_Red_FirstTable     NoIdleWorker fails
\*   MC_LevelOrder_Red_DrainFirst     TopWaitBounded fails
\*   MC_LevelOrder_Red_DebtAlone      NeverStuck fails
\*   MC_LevelOrder_Red_EvenTrade      OldExcessShrinks fails

\* Borrow the standard definitions of numbers and of the size of a set.
EXTENDS Naturals, FiniteSets

\* The knobs of a run. Each configuration file (MC_LevelOrder_*.cfg) gives them values.
CONSTANTS
  \* The compaction workers (Options::max_background_compactions of them, src/options.rs).
  Workers,
  \* The parts of the key space, as numbers. A table below level 0 holds keys of one part, and
  \* only touches the tables of the next level of the same part. A level 0 table holds keys of all.
  Parts,
  \* How many levels, counted from level 1, have a target. The level after them takes whatever
  \* comes: it stands for everything deeper.
  Depth,
  \* How many level 0 tables make a pass on level 0 due (`l0_compaction_trigger`).
  Trigger,
  \* How many level 0 tables stop writes (`level0_stop_writes_trigger`).
  Stop,
  \* The target of every level that has one, in units (`level_target_size`).
  Target,
  \* What each part of level 1 holds when the database opens, in units.
  Start,
  \* "none" for the design, or the name of one planted bug.
  Mode

\* TLC refuses a configuration with no worker,
ASSUME Cardinality(Workers) > 0
\* with key parts that are not numbers,
ASSUME Parts \subseteq Nat /\ Parts # {}
\* with no level that has a target,
ASSUME Depth \in Nat \ {0}
\* with a trigger of no table, or a stop below the trigger,
ASSUME Trigger \in Nat \ {0} /\ Stop \in Nat /\ Stop >= Trigger
\* with a target of nothing,
ASSUME Target \in Nat \ {0}
\* with a start that is no amount,
ASSUME Start \in Nat
\* or with a bug it does not know.
ASSUME Mode \in {"none", "TopFirst", "StopAtBusy", "FirstTable", "DrainFirst", "DebtAlone",
                 "LateDebt", "LatePayment", "EvenTrade"}

\* The state: everything that changes from one step to the next. Each line says what the variable
\* stands for in the real program.
VARIABLES
  \* How many tables level 0 holds (Version::levels[0], src/engine/manifest.rs).
  top,
  \* held[j][p]: how many units of part p level j holds, for each level with a target
  \* (Version::level_size, src/engine/manifest.rs).
  held,
  \* debt[j]: what level j still has to hand on before a pass may bring it more while it is over
  \* twice its target (Debts, src/engine/compaction/debt.rs).
  debt,
  \* job[w]: the pass worker w runs, or None. A pass says its level, its part of the keys, how many
  \* level 0 tables it took, and whether it has paid its own level's debt off. Its tables carry
  \* LiveSst::claimed.
  job,
  \* late[w]: only for the bugs "LateDebt" and "LatePayment": what worker w's last pass brought, or
  \* paid, and has not been written down yet. Always 0 otherwise.
  late,
  \* A ghost (bookkeeping the program does not have; it only lets a promise be stated): how many
  \* passes were run below because level 0, being due, was held back, since its last pass.
  waited,
  \* A ghost: what level 1 held when the last pass into it started, if that was more than twice its
  \* target; 0 if not.
  before,
  \* A ghost: whether a pass into level 1 ever found it over twice its target and no smaller than
  \* the pass before did.
  stuck

\* Every variable, so a step that changes none of them is a stutter.
vars == <<top, held, debt, job, late, waited, before, stuck>>

----------------------------------------------------------------------------
\* Helpers.

\* No pass: what job[w] holds while worker w is idle.
None == [level |-> 0, part |-> 0, tables |-> 0, paid |-> FALSE]

\* The levels that have a target.
Levels == 1..Depth

\* The sum of f[p] over the parts in S.
RECURSIVE Sum(_, _)
\* Nothing to add up gives 0; otherwise take one part, and add the rest.
Sum(f, S) == IF S = {} THEN 0 ELSE LET p == CHOOSE p \in S : TRUE IN f[p] + Sum(f, S \ {p})

\* What level j holds in all.
Size(j) == Sum(held[j], Parts)

\* The larger of two numbers.
Max(a, b) == IF a >= b THEN a ELSE b

\* Level j holds more than twice its target.
Over(j) == Size(j) > 2 * Target

\* The slots a pass on level i, part p, works on: a slot is a level and a part. A pass on level 0
\* takes every table of level 0 and rewrites all of level 1. A deeper pass takes a table of one
\* part and rewrites that part one level down.
Slots(i, p) ==
  \* Level 0: every part, there and in level 1.
  IF i = 0 THEN {<<j, q>> : j \in {0, 1}, q \in Parts}
  \* Deeper: the one part, there and one level down.
  ELSE {<<i, p>>, <<i + 1, p>>}

\* Every slot some running pass holds.
Busy == UNION {Slots(job[w].level, job[w].part) : w \in {v \in Workers : job[v] # None}}

\* Is there something to do on level i? Level 0 once it has `Trigger` tables, a deeper level once
\* it is over its target.
Due(i) == IF i = 0 THEN top >= Trigger ELSE Size(i) > Target

\* THE RULE. A pass on level i is held back while the level it would fill is over twice its target
\* and still owes. The level after the last one with a target takes whatever comes.
Held(i) == i + 1 \in Levels /\ Over(i + 1) /\ debt[i + 1] > 0

\* The same as the configured engine has it: the rule, or a planted bug.
HeldBack(i) ==
  \* The bug "TopFirst": nothing is ever held back.
  CASE Mode = "TopFirst"   -> FALSE
    \* The bug "DrainFirst": a level over twice its target takes nothing, debt or not.
    [] Mode = "DrainFirst" -> i + 1 \in Levels /\ Over(i + 1)
    \* The bug "DebtAlone": a level that owes takes nothing, over or not.
    [] Mode = "DebtAlone"  -> i + 1 \in Levels /\ debt[i + 1] > 0
    \* The design, and the bugs that are elsewhere.
    [] OTHER               -> Held(i)

\* The parts of level i a pass could take now: it holds a table there, and no running pass holds
\* that table or the ones below it. A pass on level 0 has no part of its own: any one part stands
\* for all of them.
Free(i) ==
  \* The parts p
  {p \in Parts :
     \* that hold a table of the level (level 0 is looked at only when it is due),
     /\ (i = 0 \/ held[i][p] > 0)
     \* that the choice does not double for level 0,
     /\ (i = 0 => \A q \in Parts : p <= q)
     \* and whose tables, there and below, no running pass holds.
     /\ Slots(i, p) \cap Busy = {}}

\* What the bug "FirstTable" looks at: the first part of level i that has a table no pass took as
\* its own. It is only good when it is free with the tables below it.
FirstOnly(i) ==
  \* Does worker w run a pass that fills part p of level i?
  LET into(w, p) == job[w] # None /\ job[w].level < i /\ <<i, p>> \in Slots(job[w].level, job[w].part)
      \* How many tables of part p are taken.
      taken(p) == IF \E w \in Workers : into(w, p)
                    \* A pass into the part holds everything there.
                    THEN held[i][p]
                    \* Otherwise count the passes out of it.
                    ELSE Cardinality({w \in Workers : /\ job[w] # None
                                                      /\ job[w].level = i
                                                      /\ job[w].part = p})
      \* The parts with a table left.
      left == {p \in Parts : held[i][p] > taken(p)}
  \* The first of them, if it is free at all; a level with nothing left offers nothing.
  IN {p \in left : (\A q \in left : p <= q) /\ p \in Free(i)}

\* The parts of level i the configured engine would take.
Takes(i) == IF Mode = "FirstTable" /\ i > 0 THEN FirstOnly(i) ELSE Free(i)

\* The levels a worker could run a pass on: due, not held back, and with a table to take.
Open == {i \in 0..Depth : Due(i) /\ ~HeldBack(i) /\ Takes(i) # {}}

\* The level a worker that looks now would work on, as a set of none or one. The walk goes from
\* the top and takes the first open level.
Choice ==
  \* The bug "StopAtBusy": only the first level that is due is looked at, so when that one is busy
  \* nothing is taken.
  IF Mode = "StopAtBusy"
    \* The first level due and not held back, if it is open.
    THEN {i \in Open : \A j \in 0..Depth : j < i => ~Due(j) \/ HeldBack(j)}
    \* The design: the first open level.
    ELSE {i \in Open : \A j \in Open : i <= j}

\* What level j owes once a pass brought it n units: a fresh start when it is not over twice its
\* target, and twice that on top of what it owes when it is (Debts::take_on).
Owes(j, n) ==
  \* Not over: what the pass brings.
  IF ~Over(j) THEN n
  \* Over, and the bug "EvenTrade": once what it brings.
  ELSE IF Mode = "EvenTrade" THEN debt[j] + n
  \* Over: twice.
  ELSE debt[j] + 2 * n

\* How many units a pass on level i that took n level 0 tables brings the next level.
Brings(i, n) == IF i = 0 THEN n * Cardinality(Parts) ELSE 1

----------------------------------------------------------------------------
\* Actions.

\* The start: an empty level 0, level 1 as the database opened, nothing else, no pass.
Init ==
  \* No table in level 0.
  /\ top = 0
  \* Level 1 holds what it opened with, the levels below nothing.
  /\ held = [j \in Levels |-> [p \in Parts |-> IF j = 1 THEN Start ELSE 0]]
  \* Nothing is owed: the debts are not kept on disk.
  /\ debt = [j \in Levels |-> 0]
  \* No worker runs a pass.
  /\ job = [w \in Workers |-> None]
  \* Nothing waits to be written down.
  /\ late = [w \in Workers |-> 0]
  \* Level 0 has waited for nothing.
  /\ waited = 0
  \* No pass into level 1 has started.
  /\ before = 0
  \* So none found it no smaller.
  /\ stuck = FALSE

\* A memtable is flushed into level 0. Writes stop at the stop trigger, so no table comes then.
Flush ==
  \* When: writes are not stopped.
  /\ top < Stop
  \* One table more.
  /\ top' = top + 1
  \* Nothing else changes.
  /\ UNCHANGED <<held, debt, job, late, waited, before, stuck>>

\* Worker w looks for a pass and starts it: it claims the tables, takes the debt on, and from
\* here on merges. It never waits for another worker.
Look(w) ==
  \* When: w is idle and has nothing left to write down.
  /\ job[w] = None /\ late[w] = 0
  \* It takes the level the walk gives, and any table that will do there.
  /\ \E i \in Choice : \E p \in Takes(i) :
       \* A pass on level 0 takes every table it holds now.
       LET n == IF i = 0 THEN top ELSE 1
       \* The pass is w's, its tables claimed.
       IN /\ job' = [job EXCEPT ![w] = [level |-> i, part |-> p, tables |-> n, paid |-> FALSE]]
          \* The level it fills owes what it brings (the bug "LateDebt" does this at the end).
          /\ debt' = IF i + 1 \in Levels /\ Mode # "LateDebt"
                       \* It has a target: its debt goes up, or starts afresh.
                       THEN [debt EXCEPT ![i + 1] = Owes(i + 1, Brings(i, n))]
                       \* It has none, or the bug is planted: no debt changes.
                       ELSE debt
          \* The ghost: level 0's own pass ends its wait; a pass run while every level above is
          \* idle or held back, level 0 among them, is one it waited for.
          /\ waited' = IF i = 0 THEN 0
                       \* Is level 0 due, and is every due level above this one held back?
                       ELSE IF Due(0) /\ \A j \in 0..(i - 1) : Due(j) => HeldBack(j)
                         \* Yes: level 0 waited for this pass too.
                         THEN waited + 1
                         \* No: this pass runs beside level 0's own.
                         ELSE waited
          \* The ghost: what level 1 holds as a pass into it starts, if over twice its target.
          /\ before' = IF i # 0 THEN before ELSE IF Over(1) THEN Size(1) ELSE 0
          \* The ghost: is that no less than at the pass before?
          /\ stuck' = (stuck \/ (i = 0 /\ Over(1) /\ before > 0 /\ Size(1) >= before))
  \* Nothing moved yet.
  /\ UNCHANGED <<top, held, late>>

\* What level j owes with one unit paid off, if it owed any.
Less(j) == IF debt[j] > 0 THEN debt[j] - 1 ELSE 0

\* Worker w's pass has written its output, and pays off what it is about to take out of its level.
\* Its tables are still claimed, and still there for everybody else.
Pay(w) ==
  \* When: w runs a pass that has not paid, out of a level with a target,
  /\ job[w].level \in Levels /\ ~job[w].paid
  \* and the bug that pays after the install is not planted.
  /\ Mode # "LatePayment"
  \* One unit less is owed.
  /\ debt' = [debt EXCEPT ![job[w].level] = Less(job[w].level)]
  \* It has paid.
  /\ job' = [job EXCEPT ![w].paid = TRUE]
  \* Nothing moved yet.
  /\ UNCHANGED <<top, held, late, waited, before, stuck>>

\* Worker w's pass ends: its output takes the place of its input in one step, and its tables are
\* free again.
Finish(w) ==
  \* When: w runs a pass,
  /\ job[w] # None
  \* and has paid: level 0 owes nothing, and the bug "LatePayment" pays later.
  /\ job[w].paid \/ job[w].level = 0 \/ Mode = "LatePayment"
  \* i: its level.
  /\ LET i == job[w].level
         \* n: the level 0 tables it took.
         n == job[w].tables
         \* p: its part.
         p == job[w].part
         \* What each part of level j gains from the pass.
         gain(j, q) == IF j = i + 1 /\ (i = 0 \/ q = p) THEN (IF i = 0 THEN n ELSE 1) ELSE 0
         \* What each part of level j loses to it.
         loss(j, q) == IF j = i /\ q = p THEN 1 ELSE 0
     \* A pass on level 0 took its tables; the ones flushed since stay.
     IN /\ top' = IF i = 0 THEN top - n ELSE top
        \* The units move one level down.
        /\ held' = [j \in Levels |-> [q \in Parts |-> held[j][q] + gain(j, q) - loss(j, q)]]
        \* The two late bugs let go of the tables with something still to be written down.
        /\ late' = CASE Mode = "LateDebt" /\ i + 1 \in Levels -> [late EXCEPT ![w] = Brings(i, n)]
                     \* What it paid, for a pass out of level 1.
                     [] Mode = "LatePayment" /\ i = 1          -> [late EXCEPT ![w] = 1]
                     \* The design has written both down already.
                     [] OTHER                                  -> late
  \* The worker is idle and its tables are free.
  /\ job' = [job EXCEPT ![w] = None]
  \* The debts changed before, and the ghosts change where a pass starts.
  /\ UNCHANGED <<debt, waited, before, stuck>>

\* Only the bugs "LateDebt" and "LatePayment": worker w writes down what its last pass brought, or
\* paid, some time later. Only level 1 matters here, so the debt is level 1's.
WriteDown(w) ==
  \* When: something is left to write down.
  /\ late[w] > 0
  \* Level 1 owes it now, or has paid it.
  /\ debt' = [debt EXCEPT ![1] = IF Mode = "LatePayment" THEN Less(1) ELSE Owes(1, late[w])]
  \* It is written down.
  /\ late' = [late EXCEPT ![w] = 0]
  \* Nothing else changes.
  /\ UNCHANGED <<top, held, job, waited, before, stuck>>

\* Every step the system can take.
Next ==
  \* A flush, or a worker that starts a pass, pays, ends one, or writes something down late.
  \/ Flush \/ \E w \in Workers : Look(w) \/ Pay(w) \/ Finish(w) \/ WriteDown(w)

\* Every behaviour: start in Init, then take Next steps or stutter.
Spec == Init /\ [][Next]_vars

----------------------------------------------------------------------------
\* Invariants.

\* What passes into level j can bring at once. Level 0 is one pass at a time, of at most `Stop`
\* tables. Deeper, each worker can bring one unit.
Inflow(j) == IF j = 1 THEN Stop * Cardinality(Parts) ELSE Cardinality(Workers)

\* Every variable holds what its comment says.
TypeOK ==
  \* Level 0 never passes the stop trigger.
  /\ top \in 0..Stop
  \* Every level holds an amount of every part.
  /\ held \in [Levels -> [Parts -> Nat]]
  \* Every debt is an amount.
  /\ debt \in [Levels -> Nat]
  \* Every worker is idle or on a pass of some level.
  /\ \A w \in Workers : job[w] = None \/ (job[w].level \in 0..Depth /\ job[w].tables > 0)
  \* What is still to be written down is an amount.
  /\ late \in [Workers -> Nat]
  \* So is the wait.
  /\ waited \in Nat
  \* So is what level 1 held.
  /\ before \in Nat
  \* And that is said to have got no smaller, or not.
  /\ stuck \in BOOLEAN

\* What is about to leave level j: the units of passes that have paid for them and not installed yet.
Leaving(j) ==
  \* One unit for each worker on such a pass.
  Cardinality({w \in Workers : job[w].level = j /\ job[w].paid})

\* THE HEADLINE. A level never holds more than twice its target, or what it opened with, plus what
\* can be on its way into it at once. Example ruled out: level 1 at 40 times its target, because
\* every pass was one on level 0. The program needs this because writes stopped at the stop trigger
\* wait for one pass on level 0, and that pass rewrites level 1. Lean: level_bounded.
LevelsBounded ==
  \* For every level with a target,
  \A j \in Levels :
    \* what it holds, less what is already paid for and about to leave, is within the bound.
    Size(j) - Leaving(j) <= Max(2 * Target, IF j = 1 THEN Start * Cardinality(Parts) ELSE 0) + Inflow(j)

\* While something is due and no pass runs, a worker that looks finds one to run. Example ruled out:
\* level 0 held back by a debt of level 1, and level 1 with nothing due, so that nobody ever pays
\* the debt and writes stop for good. Lean: some_level_runs.
NeverStuck ==
  \* No pass runs, something is due:
  ((\A w \in Workers : job[w] = None) /\ \E i \in 0..Depth : Due(i))
    \* then the walk gives a level.
    => Choice # {}

\* Level 0 waits for no more passes than twice the units it brought in, once for each level below
\* that owes, and for each worker that may be paying at the same time. Example ruled out: a database
\* that opened with a level 1 of 50 gigabytes takes no write until all of it is merged down.
TopWaitBounded ==
  \* The passes level 0 waited for, against twice what one pass of its own can bring.
  waited <= 2 * Inflow(1) * Depth * Cardinality(Workers)

\* A level 1 that opened too big gets smaller, by the time the next pass into it starts, while it is
\* over twice its target. Example ruled out: a database opens with a level 1 of 3 gigabytes, writes
\* never pause, and it is 3 gigabytes a day later, with every pass on level 0 rewriting all of it.
\* Lean: excess_shrinks.
OldExcessShrinks ==
  \* No pass found it no smaller than the one before did.
  ~stuck

\* A worker that looks never goes to sleep with a pass it could run: some level is due, may take a
\* pass by the rule, and has a free table with the tables below it free. Example ruled out: a second
\* worker that sees level 0 busy and sleeps while level 2 waits.
NoIdleWorker ==
  \* Some level could be worked on, by the rule itself:
  (\E i \in 0..Depth : Due(i) /\ ~Held(i) /\ Free(i) # {})
    \* then the walk gives a level.
    => Choice # {}

====
