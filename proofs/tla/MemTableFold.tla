---- MODULE MemTableFold ----
\* A hot key's merge operands in one memtable, the fold a reader may record
\* over a run of them, and what a point read, a scan and a commit check make
\* of it (#323).
\*
\* The memtable keeps every operand as its own entry, so the WAL, the tables
\* and every validation walk see the writes as the caller made them. Beside
\* them it keeps, per key, a fold over a run of K or more operands: the value
\* the run builds, at the sequence of the run's newest operand, with the
\* sequence of the lowest entry its bytes hold. A read at or above that
\* sequence takes the fold and skips the operands under it; a read below sees
\* them. That is a pure cost bound, so no read and no check may answer
\* differently from the unfolded memtable: INV_Reads covers every snapshot
\* on the point read, INV_Scan every bounded and unbounded scan, and
\* INV_Validation every commit check. The fold byte budget is a cost guard
\* too, and INV_Budget holds it at every state.
\*
\* # The actors, and why they are actors
\*
\* The code these mirror:
\*
\*   Commit   a commit is decided and takes the next sequence
\*            (src/engine/commit/descriptor.rs).
\*   Apply    whichever thread reaches a decided slot inserts its entry
\*            (src/engine/commit/ordered.rs). Threads race, so entries land
\*            out of sequence order: the model applies any decided, unapplied
\*            sequence, in any order.
\*   Publish  the read horizon moves to a sequence only once every entry at
\*            or below it is applied (read_horizon.rs, H1 and H2), so it is
\*            always a fully applied prefix, and it only rises.
\*   Record   a reader that walked K or more operands records their fold
\*            (MemTable::fold_long_run), over the key's base or over the
\*            fold an earlier reader recorded (a chained fold). It does so
\*            only at a snapshot at or below the published sequence, only
\*            when no range tombstone reaches into the run, and only when
\*            its bytes fit the fold budget (FoldBudget::reserve).
\*   Replay   an open rebuilds the memtable from the log with no fold held
\*            (rewrite_recovered_memtable_to_wal, replay_logs): a folded key
\*            folds again on its next read.
\*
\* # A tiny concrete example, K = 2
\*
\* Put 0 at 1, merge 1 at 2, merge 2 at 3, all applied and published through
\* 3. A read at 3 walks the operands 1 and 2 and records the fold "0,1,2" at
\* 3 with low 1. A read at 4 takes that fold and returns 0,1,2, which is what
\* the unfolded read returns too. Had the write at 2 not applied when the fold
\* was recorded, the fold would say 0,2 and lose the 1: that is why Record
\* waits for the sequence to be published. Had a range delete at 3 arrived
\* first, the fold's bytes would hold what the delete hides: that is why a
\* tombstone reaching into the run stops it folding, and why a read refuses a
\* fold a tombstone reaches into (the Tombstone mutant skips that check).
\*
\* Correspondence (source lines at this change):
\* seqs: MemTable::put (src/engine/memtable.rs:240), MemTable::merge
\*   (src/engine/memtable.rs:253) and MemTable::delete_range
\*   (src/engine/memtable.rs:492) insert the decided writes.
\* applied: Ordered::commit_alone and pipeline.rs::settle apply decided
\*   slots out of order (src/engine/commit/ordered.rs, pipeline.rs);
\*   Ordered::roll_back rebuilds the memtable and resets `mem_used`
\*   (src/engine/commit/ordered.rs:759).
\* folds: FoldIndex in src/engine/memtable/fold.rs. MemTable::fold_long_run
\*   (src/engine/memtable.rs:354) records one: FoldIndex::admit
\*   (src/engine/memtable/fold.rs:497) reserves its bytes before the operator
\*   runs and FoldIndex::publish (src/engine/memtable/fold.rs:537) keeps
\*   RETAINED. FoldBudget::reserve (src/engine/memtable/fold.rs:749) and adjust
\*   (src/engine/memtable/fold.rs:766) cap the fold bytes; a fold buffer's
\*   Charge gives them back when it is freed (fold.rs:715), so the real count
\*   is at least HeldBytes and the code refuses at least where the model does.
\*   MemTable::fold_at_or_below_hidden (src/engine/memtable.rs:323) applies
\*   the tombstone check via Fold::survives (src/engine/memtable/fold.rs:165).
\* published: ReadHorizon::publish (src/engine/read_horizon.rs:59), called
\*   by visible_seq.publish(last) after a settle
\*   (src/engine/commit/ordered.rs:368, ordered.rs:689, pipeline.rs:921).
\* dropped: FoldIndex::publish's RETAINED trim (src/engine/memtable/fold.rs:583),
\*   which quiesces the retired list so an evicted fold's buffer is freed
\*   promptly (src/engine/read_view.rs:352).
\* Init: RegolithEngine::open (src/engine/mod.rs:682).
\* Commit: commit/pipeline.rs::decide (pipeline.rs:471) and descriptor.rs.
\* Apply: Ordered::commit_alone (ordered.rs:302) and pipeline.rs::settle
\*   (pipeline.rs:724).
\* Publish: visible_seq.publish (ordered.rs:368, ordered.rs:689,
\*   pipeline.rs:921) calling ReadHorizon::publish (read_horizon.rs:59).
\* Record: MemTable::fold_long_run (src/engine/memtable.rs:354),
\*   FoldIndex::admit (src/engine/memtable/fold.rs:497) and
\*   FoldIndex::publish (src/engine/memtable/fold.rs:537).
\* Replay: replay_logs (src/engine/recovery.rs:37) and
\*   rewrite_recovered_memtable_to_wal (src/engine/recovery.rs:268).
\* RefRead: RegolithEngine::get_with_merge (src/engine/mod.rs:1937) over
\*   MemTable::collect_merge_chain (src/engine/memtable/key_walk.rs:78).
\* ReadPoint: same collect_merge_chain walk.
\* ReadScan: MemtableLevelIter (src/engine/iterator.rs:276), its fold_of
\*   (src/engine/iterator.rs:470), step_forward (iterator.rs:515) and
\*   step_backward (iterator.rs:565) handling the from filter, the sticky
\*   plan (planned/plan_key), served, and the skip past covered entries.
\* FoldKind/FoldStale: commit/read_rules.rs:534, ReadRule::Parts and touches.
\* INV_Reads: every_snapshot_reads_as_the_unfolded_memtable_does
\*   (src/engine/memtable/fold/tests.rs:256).
\* INV_Scan: fold_scan_tests (src/engine/iterator.rs:3000) and
\*   fold_cursor_tests (src/engine/iterator.rs:3353).
\* INV_Validation: read_rules.rs:379 fold_validation_tests.
\* INV_Budget: the_fold_index_holds_no_fold_past_its_budget
\*   (src/engine/memtable/fold/tests.rs:1016).
EXTENDS Naturals, Sequences, FiniteSets, TLC

\* Bug names the mistake a configuration plants: None, Below, Double, Operand,
\* Tombstone, LowTooHigh, BelowTombstone, AbovePublished, NoValidation, From,
\* Sticky, Served or Budget. K is the operands one fold covers. Cap bounds the
\* writes decided, so the model stays finite. OutsideBase is the value an older
\* source holds under a key this memtable has no base for. Budget is the
\* fold byte budget FoldIndex charges against.
CONSTANTS Bug, K, Cap, OutsideBase, Budget

\* The writes decided so far, oldest first: each with its kind, the bytes it
\* writes and the parts it touches. A "rt" write is a range delete covering
\* the key at its sequence.
VARIABLES seqs

\* The sequences applied to the memtable. Threads apply decided slots out of
\* order, so this is any subset of the decided sequences.
VARIABLES applied

\* The key's folds, oldest first: each with the sequence it sits at, the
\* lowest sequence its bytes hold an entry at, whether its bytes are the key's
\* whole state, and those bytes.
VARIABLES folds

\* The published read horizon: the newest sequence every entry at or below is
\* applied at.
VARIABLES published

\* Whether a Record has ever dropped a fold past RETAINED. Nothing in the
\* program mirrors it: it is there so the eviction witness can tell a drop
\* from merely holding RETAINED folds.
VARIABLES dropped

\* Every variable, as the specification's unchanged-tuple.
vars == <<seqs, applied, folds, published, dropped>>

\* The folds held, as a set, for the folds that a read may use.
Held == {folds[i] : i \in 1..Len(folds)}

\* The sequences of the folds held.
HeldSeqs == {folds[i].at : i \in 1..Len(folds)}

\* The heap bytes one fold is charged: the length of its folded bytes.
FoldCharge(f) == Len(f.bytes)

\* Add a list of naturals.
RECURSIVE SeqSum(_)
\* Empty list sums to zero.
SeqSum(xs) == IF Len(xs) = 0 THEN 0 ELSE Head(xs) + SeqSum(Tail(xs))

\* Bytes all held folds are charged against FoldBudget::bytes.
HeldBytes == SeqSum([i \in 1..Len(folds) |-> FoldCharge(folds[i])])

\* The folds one key keeps, as FoldIndex's RETAINED has it: a dropped fold
\* only costs a snapshot the operands under it, never an answer.
RETAINED == 2

\* The largest element of a nonempty set of naturals.
Max(S) == CHOOSE m \in S : \A n \in S : n <= m

\* Join values oldest first.
RECURSIVE Concat(_)
\* Nothing left to join.
Concat(fs) == IF Len(fs) = 0 THEN <<>> ELSE Head(fs) \o Concat(Tail(fs))

\* Put fold f into fs, which is ascending by sequence, keeping that order.
RECURSIVE Insert(_, _)
\* Before the first fold above it, or after every fold.
Insert(fs, f) == IF Len(fs) = 0 \/ f.at < Head(fs).at
                 \* It goes before the rest.
                 THEN <<f>> \o fs
                 \* It goes somewhere after the head.
                 ELSE <<Head(fs)>> \o Insert(Tail(fs), f)

\* The applied sequences a read at snapshot n can see.
Seen(n) == {i \in applied : i <= n}

\* The newest range delete a read at n can see, or 0. It hides every entry at
\* or below its sequence.
Hidden(n) ==
  \* The visible range-delete sequences.
  LET rts == {i \in Seen(n) : seqs[i].kind = "rt"}
  \* None means nothing is hidden.
  IN IF rts = {} THEN 0 ELSE Max(rts)

\* The newest put a read at n can see above sequence a, or 0.
BaseAt(a, n) ==
  \* The visible put sequences above a.
  LET puts == {i \in Seen(n) : i > a /\ seqs[i].kind = "put"}
  \* None means the window has no base.
  IN IF puts = {} THEN 0 ELSE Max(puts)

\* The visible merge operands above sequence a at n, oldest first.
OpsAbove(a, n) ==
  \* The sequences, in sequence order.
  SelectSeq([i \in 1..n |-> i],
            LAMBDA i: i \in applied /\ i > a /\ seqs[i].kind = "merge")

\* The operands above sequence a at n, joined oldest first.
MergesUpTo(a, n) ==
  \* Their values, oldest first.
  Concat([j \in 1..Len(OpsAbove(a, n)) |-> seqs[OpsAbove(a, n)[j]].val])

\* The value a read at n returns reading from a window that starts above a:
\* the newest put above a, or the older source's value, or - above a range
\* delete - nothing, then the operands above that.
ReadFrom(a, n) ==
  \* The newest put the read can see above a.
  LET base == BaseAt(a, n)
  \* A put contributes its value; no base above a tombstone means the delete
  \* hides everything under the operands; no base and no tombstone means the
  \* older source does.
      head == IF base > 0 THEN seqs[base].val
              \* A range delete starts the window: nothing to read there.
              ELSE IF a > 0 THEN <<>>
              \* No base and no tombstone: the older source's value.
              ELSE <<OutsideBase>>
  \* The head under the operands above it, and the operands in order.
  IN head \o MergesUpTo(Max({a, base}), n)

\* The value the key reads at n with no fold at all: what the window from the
\* newest range delete the read can see holds.
RefRead(n) ==
  \* The newest range delete the read can see starts the window.
  LET hidden == Hidden(n)
  \* A put below the delete is hidden; one above it is the base.
  IN ReadFrom(hidden, n)

\* The fold at sequence a.
FoldAt(a) ==
  \* The one held fold that sits there.
  CHOOSE f \in {g \in Held : g.at = a} : TRUE

\* The folds a read at n may use by sequence: at or below the snapshot, and
\* no visible range delete reaching into their bytes.
Usable(n) ==
  \* The fold sequences at or below the snapshot.
  LET atOrBelow == HeldSeqs \cap 0..n
  \* Of those, the ones no visible tombstone reaches into.
  IN {a \in atOrBelow : Hidden(n) < FoldAt(a).low}

\* The newest fold a read at n may stop at, or 0 when none. The Tombstone
\* mutant skips the tombstone check, so a fold holding deleted data is served.
TopFold(n) ==
  \* The usable folds, or every fold at or below n for the mutant.
  LET usable == IF Bug = "Tombstone" THEN HeldSeqs \cap 0..n ELSE Usable(n)
  \* None means the read walks the operands themselves.
  IN IF usable = {} THEN 0 ELSE Max(usable)

\* The newest fold held, whatever the snapshot: what the Below mutant reads.
NewestFold ==
  \* None held means there is none to take wrongly.
  IF HeldSeqs = {} THEN 0 ELSE Max(HeldSeqs)

\* What a fold contributes before the operands above it: a value fold holds
\* its base, and an operand fold builds on the older source - unless a range
\* delete the read can see stands in as a deletion, which hides that source.
FoldHead(a, n) ==
  \* The fold the read stops at.
  LET f == FoldAt(a)
  \* A value fold already holds the run's base.
  IN IF f.kind = "value" THEN <<>>
  \* An operand fold under a visible range delete builds on the deletion.
     ELSE IF Hidden(n) > 0 THEN <<>>
  \* The Operand mutant treats an operand fold as a value and loses the base.
     ELSE IF Bug = "Operand" THEN <<>>
  \* A correct read builds it on the older source's value.
     ELSE <<OutsideBase>>

\* The value a read at n returns when it stops at the fold at a.
StopAtFold(a, n) ==
  \* The fold's own bytes.
  LET bytes == FoldAt(a).bytes
  \* The operands above it that the read can see.
      above == MergesUpTo(a, n)
  \* The Double mutant applies the operands the fold already holds as well.
  IN IF Bug = "Double"
     \* The mutant also applies the operands the fold already holds.
     THEN FoldHead(a, n) \o bytes \o MergesUpTo(0, a) \o above
  \* A correct read takes the fold and no operand under it.
     ELSE FoldHead(a, n) \o bytes \o above

\* The value a read at n returns: the walk stops at the newer of the newest
\* usable fold and the newest put in the read's window.
Read(n) ==
  \* The fold to stop at, and the Below mutant's newest fold when none is
  \* usable.
  LET checked == TopFold(n)
      \* The Below mutant serves a fold to a snapshot under it.
      fold == IF Bug = "Below" /\ checked = 0 THEN NewestFold ELSE checked
  \* The newest put in the read's window, which also ends the walk.
      put == BaseAt(Hidden(n), n)
  \* The fold above the put holds the state the put would give.
  IN IF fold > put THEN StopAtFold(fold, n)
  \* A put above every usable fold ends the walk.
     ELSE IF put > 0 THEN seqs[put].val \o MergesUpTo(put, n)
  \* A tombstone, or nothing, and the operands over it.
     ELSE ReadFrom(Hidden(n), n)

\* A point read at n: the merge-chain read, which serves a fold only when no
\* visible range delete reaches into it.
ReadPoint(n) ==
  \* The read above already takes the checked fold.
  Read(n)

\* The highest visible sequence a scan from bound `from` at snapshot n reads:
\* min(from, n), with 0 meaning an unbounded seek.
ScanUpper(from, n) ==
  \* Unbounded reads to the snapshot.
  IF from = 0 THEN n
  \* A bounded seek reads no newer than its bound.
  ELSE IF from < n THEN from ELSE n

\* The newest visible put in a scan's window (Hidden(n), upper], or 0.
ScanPut(upper, n) ==
  \* The newest put above the visible range delete, at the window's bound.
  BaseAt(Hidden(n), upper)

\* The visible merge operands in (a, upper], joined oldest first.
ScanMerges(a, upper) ==
  \* The point read's operand join at the scan's upper bound.
  MergesUpTo(a, upper)

\* The value an unfolded scan reading entries up to `upper` at snapshot n
\* returns: the same walk as RefRead, confined to entries at or below upper.
RefScanUpper(upper, n) ==
  \* The newest put inside the window, and the bytes it or the older source
  \* gives the scan.
  LET p == ScanPut(upper, n)
      \* The bytes the scan starts from.
      head == IF p > 0 THEN seqs[p].val
              \* A visible range delete hides this and every older entry.
              ELSE IF Hidden(n) > 0 THEN <<>>
              \* No base here: the older source supplies it.
              ELSE <<OutsideBase>>
  \* The head under the operands above the newest put or tombstone.
  IN head \o ScanMerges(Max({p, Hidden(n)}), upper)

\* The value an unfolded scan from bound `from` at snapshot n returns.
RefScan(from, n) ==
  \* The scan reads only entries at or below its bound, and never past the
  \* snapshot. Because the model holds one key's run, `from` is the highest
  \* sequence a seek at or below that internal key can read.
  RefScanUpper(ScanUpper(from, n), n)

\* The newest visible point entry of a scan window (Hidden(n), upper], or 0.
NewestScanPoint(upper, n) ==
  \* The applied point entries inside the window.
  LET points == {i \in applied : i <= upper /\ i > Hidden(n) /\ seqs[i].kind /= "rt"}
  \* No point entry means the scan reads the tombstone or older source.
  IN IF points = {} THEN 0 ELSE Max(points)

\* The fold a scan from upper plans at its first entry: the newest usable
\* fold at or below the seek bound `upper` (the from filter in fold_of).
ScanFoldPlan(upper, n) ==
  \* The usable folds inside the bound.
  LET usable == Usable(n) \cap 0..upper
  \* None means the scan walks the operands itself.
  IN IF usable = {} THEN 0 ELSE Max(usable)

\* The value a scan returns once it has planned the fold at `fold`, walking
\* entries up to `upper` and serving the fold in place of the entries below it.
\* The from filter in fold_of is that plan: a fold above the seek bound is
\* not planned, and the scan walks the operands instead.
ScanAtFold(fold, upper, n) ==
  \* The newest put in the window, which may sit above the fold.
  LET p == ScanPut(upper, n)
      \* The fold's own bytes.
      bytes == FoldAt(fold).bytes
      \* The operands above it inside the scan window.
      above == ScanMerges(fold, upper)
  \* A put above the fold ends the scan before the fold is reached.
  IN IF p > fold THEN seqs[p].val \o ScanMerges(p, upper)
  \* Otherwise the fold's bytes stand in for the covered entries, with the
  \* operands above it applied on top of its head.
     ELSE FoldHead(fold, n) \o bytes \o above

\* A scan of one key at snapshot n from bound `from` (0 unbounded): the
\* iterator's MemtableLevelIter cursor with its fold guards.
ReadScan(from, n) ==
  \* The scan window, its planned fold and the From mutant's unfiltered plan.
  LET upper == ScanUpper(from, n)
      \* The fold the scan's from filter permits.
      planned == ScanFoldPlan(upper, n)
      \* The From mutant ignores the from filter and may plan a fold above
      \* the seek bound.
      plan == IF Bug = "From" THEN TopFold(n) ELSE planned
  \* The Sticky mutant lets a fold recorded after the first entry was walked
  \* replace the plan and be served on a later entry, applying the first
  \* operand twice.
  IN IF Bug = "Sticky"
     \* The newest point entry the scan meets first.
     THEN LET first == NewestScanPoint(upper, n)
          \* The first entry is a merge operand and also has a usable fold.
          IN IF first > 0 /\ seqs[first].kind = "merge"
                \* The fold's sequence is at or below the snapshot.
                /\ first \in Usable(n)
             \* The operand at first was already yielded; the late fold is
             \* then served too, duplicating it.
             THEN seqs[first].val \o ScanAtFold(first, upper, n)
             \* No late fold at the first entry: the scan plans normally.
             ELSE IF planned > 0 THEN ScanAtFold(planned, upper, n)
                  \* No fold planned: walk the operands.
                  ELSE RefScan(from, n)
  \* The Served mutant serves the fold and then reads the covered entries
     \* again instead of skipping them.
     ELSE IF Bug = "Served" /\ plan > 0
     \* The served fold and the entries it already covered below it.
     THEN ScanAtFold(plan, upper, n) \o RefScanUpper(plan - 1, n)
  \* Correct scan: serve the planned fold once and skip its covered entries,
  \* or walk the operands when none is planned.
     ELSE IF plan > 0 THEN ScanAtFold(plan, upper, n) ELSE RefScan(from, n)

\* The kind of the newest applied point write above sequence floor, or "none".
RefKind(floor) ==
  \* The applied point sequences above the floor.
  LET above == {i \in applied : i > floor /\ seqs[i].kind /= "rt"}
  \* Nothing above it means no write to report.
  IN IF above = {} THEN "none" ELSE seqs[Max(above)].kind

\* The kind a commit check is given. The fold is not an entry, so it can only
\* change the answer if a check read it as one, which is the mutant.
FoldKind(floor) ==
  \* The folds above the floor.
  LET f == HeldSeqs \cap (floor+1)..Len(seqs)
  \* A fold judged as a put refuses every part, which is the mutant.
  IN IF Bug = "NoValidation" /\ f /= {} THEN "put" ELSE RefKind(floor)

\* Whether a reader of part p at floor is refused: an applied put above it, or
\* an applied operand touching p.
RefStale(floor, p) ==
  \* Some applied write above the floor.
  \E i \in {j \in applied : j > floor} :
    \* A put replaces every part.
    \/ seqs[i].kind = "put"
    \* An operand touches the parts it names.
    \/ p \in seqs[i].parts

\* Whether that reader is refused, as the check through the fold index says.
FoldStale(floor, p) ==
  \* The folds above the floor.
  LET f == HeldSeqs \cap (floor+1)..Len(seqs)
  \* A fold read as a put refuses every part, which is the mutant.
  IN IF Bug = "NoValidation" /\ f /= {} THEN TRUE ELSE RefStale(floor, p)

\* Where the read at n starts its run: the newest fold at or below n whose
\* bytes no visible range tombstone reaches into. A fold a tombstone reaches
\* into covers hidden entries, so the run starts over above the tombstone.
FloorAt(n) ==
  \* The fold sequences at or below n.
  LET atOrBelow == HeldSeqs \cap 0..n
      \* The newest fold at or below n, or 0 when none.
      top == IF atOrBelow = {} THEN 0 ELSE Max(atOrBelow)
  \* None means the run starts at the bottom of the key's entries.
  IN IF top > 0 /\ Hidden(n) < FoldAt(top).low THEN top ELSE 0

\* The floor a read at n's fold stops above: the usable previous fold and the
\* newest visible tombstone, whichever is newer. The BelowTombstone and
\* LowTooHigh mutants ignore the tombstone here and fold the hidden entries
\* under it too.
RunFloor(n) ==
  \* The tombstone floor unless a mutant skips it.
  IF Bug = "BelowTombstone" \/ Bug = "LowTooHigh"
  \* Skip the tombstone floor.
  THEN FloorAt(n)
  \* Stop the run above the newest visible tombstone.
  ELSE Max({FloorAt(n), Hidden(n)})

\* The base a read at n would fold its run onto: the newest applied non-operand
\* above the run's floor, or 0 when the run reaches the floor or the bottom.
RunBase(n) ==
  \* The applied point writes above the floor. A range delete is not an entry
  \* at the key, so it is not a base; it hides the ones under it instead.
  LET bases == {i \in Seen(n) : i > RunFloor(n) /\ seqs[i].kind /= "merge"
                               /\ seqs[i].kind /= "rt"}
  \* None means the run has no base here.
  IN IF bases = {} THEN 0 ELSE Max(bases)

\* The operands a read at n would fold: those above the newer of its floor and
\* its base, oldest first.
RunOps(n) ==
  \* The applied operands above both.
  OpsAbove(Max({RunFloor(n), RunBase(n)}), n)

\* The fold a read at n records, when its run is one a fold covers.
RunFold(n) ==
  \* The read's previous fold, its base, and the operands over both.
  LET fold == FloorAt(n)
      \* The newest non-operand entry treating the run.
      base == RunBase(n)
      \* The operands above both.
      ops == RunOps(n)
  \* The lowest entry the fold's bytes hold: the base, the fold it continues,
  \* or its oldest operand. The LowTooHigh and BelowTombstone mutants fold
  \* through the tombstone and claim the lowest operand at or above it, so
  \* the read-side check passes and a read serves the hidden base the bytes
  \* hold. LowTooHigh takes the newest operand; BelowTombstone takes the
  \* oldest operand, which is the one above the tombstone.
      low == IF Bug = "LowTooHigh" /\ Len(ops) > 0
              \* The lying fold claims the run's newest operand.
              THEN ops[Len(ops)]
              \* The across-tombstone fold claims the oldest operand.
              ELSE IF Bug = "BelowTombstone" /\ Len(ops) > 0 THEN ops[1]
              \* A base under the run.
              ELSE IF base > 0 THEN base
              \* The fold the run continues.
              ELSE IF fold > 0 THEN FoldAt(fold).low
              \* The run's oldest operand: the bottom of the key here.
              ELSE ops[1]
  \* A run over a base, or over a value fold, is the key's whole state; the
  \* rest are operands alone.
      kind == IF base > 0 \/ (fold > 0 /\ FoldAt(fold).kind = "value")
              \* A whole state is a value; operands alone are not.
              THEN "value" ELSE "operand"
  \* The bytes it builds on: the base's value, the fold it continues, or none.
      head == IF base > 0 THEN seqs[base].val
              \* The bytes of the fold it continues.
              ELSE IF fold > 0 THEN FoldAt(fold).bytes
              \* Nothing under the run in this memtable.
              ELSE <<>>
  \* The fold, sitting at the run's newest operand.
  IN [at |-> ops[Len(ops)],
      low |-> low,
      kind |-> kind,
      bytes |-> head \o MergesUpTo(Max({RunFloor(n), base}), n),
      \* Whether it continues an older fold, rather than a base or the
      \* bottom of the key's entries.
      chained |-> (fold > 0 /\ base = 0)]

\* Nothing decided, nothing applied, no fold and nothing published.
Init ==
  \* No write decided.
  /\ seqs = <<>>
  \* Nothing applied.
  /\ applied = {}
  \* No fold held.
  /\ folds = <<>>
  \* Nothing published.
  /\ published = 0
  \* No fold dropped yet.
  /\ dropped = FALSE

\* Decide one write.
Commit ==
  \* The history stays finite.
  /\ Len(seqs) < Cap
  \* A put, replacing every part, or a merge touching one, or a range delete.
  /\ \/ seqs' = Append(seqs, [kind |-> "put",
                              val |-> <<Len(seqs) + 1>>,
                              parts |-> {0, 1}])
     \* A merge, whose operand touches one part only.
     \/ \E p \in {0, 1} : seqs' = Append(seqs, [kind |-> "merge",
                                               val |-> <<Len(seqs) + 1>>,
                                               parts |-> {p}])
     \* A range delete covering the key: no part, and it hides what it covers.
     \/ seqs' = Append(seqs, [kind |-> "rt",
                              val |-> <<>>,
                              parts |-> {}])
  \* Nothing else moves.
  /\ UNCHANGED <<applied, folds, published, dropped>>

\* Apply one decided write, in any order: whichever thread reaches the slot.
Apply ==
  \* Some decided sequence not applied yet.
  /\ \E i \in (1..Len(seqs)) \ applied :
       \* It is applied now.
       applied' = applied \cup {i}
  \* Nothing else moves: an apply inserts its entry and returns.
  /\ UNCHANGED <<seqs, folds, published, dropped>>

\* The longest prefix of decided sequences that are all applied.
AppliedPrefix ==
  \* The first decided sequence not applied one past the end when none is.
  LET first ==
        \* Nothing is missing: the prefix ends past the newest decided write.
        IF \A i \in 1..Len(seqs) : i \in applied
        \* One past the newest decided write.
        THEN Len(seqs) + 1
        \* Otherwise the least sequence that has not applied: every one
        \* below it has, which is what makes the prefix fully applied.
        ELSE CHOOSE i \in 1..Len(seqs) :
               \* It has not applied, and every sequence below it has.
               i \notin applied /\ \A j \in 1..(i - 1) : j \in applied
  \* Everything below it applied.
  IN first - 1

\* Move the published sequence up, never past what has applied.
Publish ==
  \* The sequence to publish.
  /\ \E p \in published..AppliedPrefix :
       \* Publishing rises and never outruns the applied prefix.
       published' = p
  \* No entry and no fold changes.
  /\ UNCHANGED <<seqs, applied, folds, dropped>>

\* A reader records the fold over the run it walked.
Record ==
  \* Some snapshot.
  /\ \E n \in 0..Len(seqs) :
       \* The run holds K operands, so it is worth a fold.
       /\ Len(RunOps(n)) >= K
       \* The run is counted above the newest fold at or below n, so a read
       \* that a fold answered still records one when K or more operands sit
       \* above it: the chained fold fold_long_run builds on `previous`.
       \* Above the published sequence a write can still land under the fold:
       \* the AbovePublished mutant records there anyway.
       /\ (n <= published \/ Bug = "AbovePublished")
       \* A run folds only above the newest range tombstone the read can see
       \* (RunFloor), so the fold's bytes hold no hidden entry. This guard
       \* holds for the correct run; Red_BelowTombstone is the mutant that
       \* folds through the tombstone and serves hidden bytes.
       /\ Hidden(n) < RunFold(n).low
       \* The fold's bytes must fit in the remaining fold budget: the Budget
       \* mutant records past it, like a reserve that skips its limit check.
       /\ (HeldBytes + FoldCharge(RunFold(n)) <= Budget \/ Bug = "Budget")
       \* The fold goes in by sequence, as FoldIndex::publish places it, and
       \* past RETAINED the lowest-sequence folds are dropped.
       /\ LET held == Insert(folds, RunFold(n))
              \* How many folds over RETAINED the list now holds.
              excess == Len(held) - RETAINED
          \* The newest RETAINED, or all of them when none is over.
          IN /\ folds' = IF excess > 0
                         \* Drop the `excess` lowest.
                         THEN SubSeq(held, excess + 1, Len(held))
                         \* Nothing to drop.
                         ELSE held
             \* Remember a drop, for the eviction witness.
             /\ dropped' = (dropped \/ excess > 0)
  \* No write and no publication changes.
  /\ UNCHANGED <<seqs, applied, published>>

\* An open rebuilds the memtable from the log.
Replay ==
  \* Every decided entry is in the rebuilt memtable.
  /\ applied' = 1..Len(seqs)
  \* The rebuild walks the entries and not the folds.
  /\ folds' = <<>>
  \* The open's horizon is the newest recovered sequence, which it publishes.
  /\ published' = Len(seqs)
  \* No write is decided by an open.
  /\ UNCHANGED <<seqs, dropped>>

\* One actor moves the state, or nothing does.
Next == Commit \/ Apply \/ Publish \/ Record \/ Replay
     \* Or no actor moves.
     \/ UNCHANGED vars

\* Every snapshot, the point read reads as the unfolded memtable does.
INV_Reads ==
  \* Every snapshot of the decided history.
  \A n \in 0..Len(seqs) :
    \* The merge-chain point read.
    ReadPoint(n) = RefRead(n)

\* Every snapshot and seek bound, the iterator's memtable cursor reads as the
\* unfolded scan of the same window does.
INV_Scan ==
  \* With no fold held every scan walks the operands, for every bug.
  HeldSeqs = {} \/
  \* Every snapshot of the decided history.
  \A n \in 0..Len(seqs) :
    \* Every seek bound from unbounded (0) through the snapshot.
    \A from \in 0..n :
      \* The scan read equals the unfolded scan read of its window.
      ReadScan(from, n) = RefScan(from, n)

\* The folds charged against FoldBudget never exceed its budget.
INV_Budget ==
  \* The budget guard holds at every reachable state.
  HeldBytes <= Budget

\* A commit check sees every operand, not the fold over it.
INV_Validation ==
  \* Every floor a caller can pin.
  \A floor \in 0..Len(seqs) :
    \* The newest write's kind must be the operand's.
    /\ FoldKind(floor) = RefKind(floor)
    \* And it must refuse a part exactly when the operand does.
    /\ \A p \in {0, 1} : FoldStale(floor, p) = RefStale(floor, p)

\* The witness that a GREEN run reaches a fold: "no fold was placed". It must
\* break, or the run proves nothing about folds.
NeverFolds ==
  \* No fold held at any point of the run.
  Len(folds) = 0

\* The witness that a GREEN run explores a late apply: "every applied sequence
\* is above every unpublished one". It must break, or the run only ever
\* applied in order and proved nothing about out-of-order applies.
InOrderApplies ==
  \* Nothing applied outside the prefix.
  applied = 1..AppliedPrefix

\* The witness that a GREEN run evicts: "no fold was ever dropped". It must
\* break, or the run never recorded more than RETAINED folds of one key.
Evicted ==
  \* No Record ever dropped a fold.
  ~dropped

\* The witness that a GREEN run chains folds: "no fold continues an older
\* one". It must break, or the run never folded a run above a fold.
NeverChains ==
  \* Every fold held was built on a base or on the bottom of the key.
  \A f \in Held : ~f.chained

\* The whole history: the actors above, with the reads and checks in the
\* invariants.
Spec == Init /\ [][Next]_vars
====
