---- MODULE BoundedCount ----
\* ===========================================================================
\* THE STORY
\* ===========================================================================
\* A program keeps a pile of things that must never grow past a limit: jobs
\* waiting in a queue, say, at most Bound of them. Many transactions add to
\* the pile and take from it at once. Each one must be told "no room" when
\* the pile is full, and none of them should have to wait for, or collide
\* with, another one just because both touch the same pile.
\*
\* regolith keeps the size of the pile as a number under one key: the count.
\* A transaction does not write the count. Transaction::bounded_add(key, n,
\* bound) and Transaction::bounded_sub(key, n) put a change on a queue inside
\* the transaction. When the transaction commits, the commit takes its turn
\* among all commits (the "ordered step"), and in that turn it reads the
\* count the commits before it left, adds the transaction's changes, and
\* either writes the new count together with the transaction's other writes,
\* or, when the new count would pass the bound, refuses the whole commit.
\*
\* The transaction is also told early. Each bounded_add looks at the count as
\* the transaction saw it when it began, plus the changes the transaction
\* itself has queued, and refuses on the spot when there is no room. That
\* answer is a courtesy: other commits may fill the pile after it, and then
\* the commit refuses.
\*
\* Tiny example. Bound is 2 and the count is 1. Transactions A and B begin,
\* and each adds 1. Both are told "fine" (1 + 1 is within 2). A commits: its
\* turn reads 1, writes 2. B commits: its turn reads 2, and 2 + 1 passes the
\* bound, so B is refused and nothing of B is written. The count is 2, and
\* the pile holds 2 things.
\*
\* What can go wrong, and what this model checks cannot happen:
\*   - the count passes the bound (INV_Bound);
\*   - the count differs from the number of things in the pile, because a
\*     change of a transaction that did not commit was counted, a change was
\*     lost, a count was pushed below zero and clamped, or a commit counted
\*     a write that another commit had already made (INV_CountIsPile);
\*   - a rollback to a savepoint keeps a change made after it
\*     (INV_RollbackRestores);
\*   - after a crash that keeps only the first part of the log, the count on
\*     disk differs from the pile on disk (INV_CrashAtomic);
\*   - a transaction with no competitor is told "fine" at each call and then
\*     refused at its commit (INV_RefusedOnlyAfterARace).
\*
\* The arithmetic for any numbers is proved in
\* proofs/lean/Regolith/BoundedCount.lean: settle_is_the_sum,
\* settle_within_bound, commits_keep_count_equal_pile, rollback_restores_net,
\* alone_commit_passes and repeat_conflicts_keeps_count_equal_pile. TLC checks
\* the interleavings.
\*
\* WHAT IS MODELLED, and the code each piece mirrors (src/ unless named):
\*   | Model             | Rust                                                |
\*   |-------------------|-----------------------------------------------------|
\*   | count             | the 8-byte value under the count's key, as the view |
\*   |                   | of the ordered step reads it: engine/commit/        |
\*   |                   | bounded.rs:79 decide_counts, read_u64_in_view       |
\*   | pile              | the caller's own writes that the count counts,      |
\*   |                   | which ride in the same commit (TxnRequest.ops)      |
\*   | snap[t]           | the count at the transaction's snapshot:            |
\*   |                   | transaction/bounded.rs:299 read_count               |
\*   | steps[t]          | transaction.rs `counts` (TxnBuffer<Vec<u8>, Step>), |
\*   |                   | summed by transaction/bounded.rs:326 queued_change  |
\*   | Add(t, n)         | transaction/bounded.rs:210 Transaction::bounded_add |
\*   |                   | through :280 change_count, the early check          |
\*   | Sub(t, n)         | transaction/bounded.rs:243 Transaction::bounded_sub |
\*   | Savepoint, mark   | transaction.rs:1801 set_savepoint, which keeps      |
\*   |                   | transaction/bounded.rs:345 counts_len               |
\*   | Rollback          | transaction.rs:1830 rollback_to_savepoint, which    |
\*   |                   | calls transaction/bounded.rs:351 truncate_counts    |
\*   | Commit(t)         | transaction/bounded.rs:32 net_changes, then the     |
\*   |                   | ordered step: engine/commit/pipeline.rs:648         |
\*   |                   | decide_txn calling :694 decide_counts               |
\*   | Settle            | engine/commit/bounded.rs:53 settle_count            |
\*   | Abort(t)          | transaction.rs:2098 Transaction::rollback, a drop,  |
\*   |                   | or a commit that fails validation                   |
\*   | CommitRepeat(t)   | a commit whose counted writes store what their keys |
\*   |                   | already hold: engine/commit/txn.rs:134 validate,    |
\*   |                   | with `counted` set (engine/commit/pipeline.rs:670), |
\*   |                   | takes the conflict where a commit with no count is  |
\*   |                   | let through (engine/commit/write_check.rs:86), and  |
\*   |                   | where a key the caller declared content-addressed   |
\*   |                   | is exempt (transaction/policy.rs:313 exempt_content_|
\*   |                   | addressed, which exempts nothing when `counted`)    |
\*   | log               | the write-ahead log: one record per commit, holding |
\*   |                   | the count's put and the transaction's other writes  |
\*   |                   | (decide_txn's `added` joined to the request's ops)  |
\*   | saved, rolled     | ghost: the queued net at the savepoint, and whether |
\*   |                   | the last step was a rollback; no Rust counterpart   |
\*   | raced, lonely     | ghost: whether another commit changed the count     |
\*   |                   | since a transaction began, and whether a commit was |
\*   |                   | refused for the bound without that; no counterpart  |
\*   | INV_Bound         | tests/bounded_count.rs the_commit_that_loses_the_   |
\*   |                   | race_for_the_last_room_applies_nothing, concurrent_ |
\*   |                   | writers_fill_the_bound_exactly_and_drain_it         |
\*   | INV_CountIsPile   | a_transaction_that_does_not_commit_changes_no_count,|
\*   |                   | a_decrease_makes_room_and_never_passes_zero,        |
\*   |                   | a_write_another_commit_already_made_conflicts_      |
\*   |                   | beside_a_count_change; tests/content_addressed.rs   |
\*   |                   | a_commit_that_changes_a_count_conflicts_on_a_block_ |
\*   |                   | another_commit_created                              |
\*   | INV_Rollback...   | a_savepoint_rollback_drops_the_changes_made_after_it|
\*   | INV_CrashAtomic   | a_reopen_finds_the_count_equal_to_the_entries_it_   |
\*   |                   | counts; tests/append_allocate_power_loss.rs         |
\*   |                   | a_power_cut_keeps_a_count_equal_to_what_it_counts   |
\*   | INV_RefusedOnly...| the property test any_interleaving_keeps_the_count_ |
\*   |                   | within_its_bound                                    |
\*
\* WHAT IS LEFT OUT, and why that loses nothing:
\*   - Several counts: each key is decided on its own, from its own value.
\*   - Validation of the transaction's reads: a commit that fails it reaches
\*     the ordered step's count decision never, which is Abort here.
\*   - The keys the pile is made of: a transaction's counted writes either
\*     change the pile by its net, or repeat what another commit wrote since
\*     it began and change nothing (CommitRepeat). Which keys, and how a
\*     write is judged a repeat, is RepeatableReadCommit.tla's Elided; no
\*     transaction there changes a count, so its rule stands as it is.
\*   - A key that holds a log's head or once key: bounded_add and bounded_sub
\*     refuse it where put does (transaction/bounded.rs:280 change_count
\*     calling refuse_log_key), which is LogTruncate.tla's PlainPut and its
\*     RED OpenKeys.
\*   - Appends beside a count: the count is decided before the appends are
\*     numbered (engine/commit/pipeline.rs:694), so a refused commit is Abort
\*     for AppendedEntries.tla and CommitOrderedAppend.tla, and a withdrawal
\*     (Transaction::withdraw_appended) touches the append queue only.
\*   - Different bounds in one transaction: the commit holds the net increase
\*     to the smallest, so one bound stands for it. The test
\*     a_transaction_is_decided_on_its_net_change pins the smallest.
\*   - A failed log write: the commit is discarded with its record, which is
\*     Abort; a_commit_the_log_fails_leaves_the_count_as_it_was pins it.
\*   - Group commit: a slot is applied to the view before the next is decided
\*     (CommitPipeline.tla, P2), so commits are decided one at a time here.
\*
\* CONFIGURATIONS (each GREEN must pass, each RED must break the one promise
\* it names):
\*   MC_BoundedCount_Green                  two transactions, a bound of 2,
\*                                          changes of 1 and 2, a savepoint
\*                                          and a rollback each.
\*   MC_BoundedCount_Green_Three            three transactions, a bound of 2,
\*                                          changes of 1, no savepoint.
\*   MC_BoundedCount_Red_EarlyOnly          the commit trusts the answer given
\*                                          at the call: INV_Bound.
\*   MC_BoundedCount_Red_FromSnapshot       the commit adds to the count the
\*                                          transaction began with:
\*                                          INV_CountIsPile.
\*   MC_BoundedCount_Red_CountsAborted      a transaction that does not commit
\*                                          still changes the count:
\*                                          INV_CountIsPile.
\*   MC_BoundedCount_Red_ClampAtZero        a count pushed below zero becomes
\*                                          zero: INV_CountIsPile.
\*   MC_BoundedCount_Red_RollbackKeeps      a rollback keeps the changes made
\*                                          after the savepoint:
\*                                          INV_RollbackRestores.
\*   MC_BoundedCount_Red_SeparateRecords    the count is logged in a record of
\*                                          its own: INV_CrashAtomic.
\*   MC_BoundedCount_Red_EarlyIgnoresOwn    the call forgets the
\*                                          transaction's own changes:
\*                                          INV_RefusedOnlyAfterARace.
\*   MC_BoundedCount_Red_ElidesCounted      a commit whose counted writes
\*                                          another commit already made is
\*                                          let through: INV_CountIsPile.
\*   MC_BoundedCount_Red_ExemptsCounted     the same commit, let through
\*                                          because its keys are declared
\*                                          content-addressed and exempt
\*                                          from validation: INV_CountIsPile.

\* Numbers, sequences and negative numbers.
EXTENDS Naturals, Integers, Sequences

\* The fixed inputs of a configuration.
CONSTANTS
  \* "none" for the real code, or the name of one planted bug.
  Mutant,
  \* The transactions.
  Txns,
  \* The most the pile may hold.
  Bound,
  \* The sizes one call can add or subtract.
  Sizes,
  \* The most calls one transaction makes, those a rollback drops included.
  MaxCalls,
  \* Whether transactions use a savepoint: FALSE keeps a larger run small.
  Savepoints

\* The bug names this model knows.
ASSUME Mutant \in {"none", "EarlyOnly", "FromSnapshot", "CountsAborted", "ClampAtZero",
                   "RollbackKeeps", "SeparateRecords", "EarlyIgnoresOwn", "ElidesCounted",
                   "ExemptsCounted"}

\* The state that changes from step to step.
VARIABLES
  \* The committed count: what the key holds. Mirrors the value decide_counts
  \* reads from the view.
  count,
  \* The committed pile: how many things the committed writes hold. Mirrors
  \* the caller's own keys.
  pile,
  \* Where each transaction is: "idle" (not begun), "open", or "done".
  phase,
  \* The count each open transaction saw when it began. Mirrors read_count at
  \* the snapshot.
  snap,
  \* Each transaction's queued changes, oldest first: positive for an add,
  \* negative for a subtract. Mirrors the `counts` buffer.
  steps,
  \* How many calls each transaction has made, which bounds the run. No Rust
  \* counterpart.
  calls,
  \* The length each transaction's queue had at its savepoint, or -1 while
  \* none is set. Mirrors the mark a savepoint keeps (counts_len).
  mark,
  \* The write-ahead log: one record per commit, <<change of the count,
  \* change of the pile>>. Mirrors the commit's one record.
  log,
  \* Ghost. The net of each transaction's queue at its savepoint. No Rust
  \* counterpart.
  saved,
  \* Ghost. The transaction whose rollback was the last step, or "none". No
  \* Rust counterpart.
  rolled,
  \* Ghost. Whether another transaction's commit changed the count since
  \* each transaction began. No Rust counterpart.
  raced,
  \* Ghost. Whether some commit was refused for the bound although no other
  \* commit had changed the count since its transaction began. No Rust
  \* counterpart.
  lonely

\* All of them, for "nothing else changes".
vars == <<count, pile, phase, snap, steps, calls, mark, log, saved, rolled, raced, lonely>>

\* ---------------------------------------------------------------------------
\* Small helpers
\* ---------------------------------------------------------------------------

\* The sum of a sequence of numbers.
RECURSIVE Sum(_)
\* An empty sequence sums to 0; otherwise the first plus the sum of the rest.
Sum(s) == IF s = <<>> THEN 0 ELSE Head(s) + Sum(Tail(s))

\* The net change a transaction has queued.
Net(t) == Sum(steps[t])

\* The count as transaction t reads it: the count it began with plus its own
\* queued changes. The bug forgets its own changes.
Seen(t) == IF Mutant = "EarlyIgnoresOwn" THEN snap[t] ELSE snap[t] + Net(t)

\* The sum of the first parts of all records of a log: the count a recovery
\* that kept exactly those records would find.
RECURSIVE LogCount(_)
\* An empty log leaves 0; otherwise the first record's change plus the rest.
LogCount(l) == IF l = <<>> THEN 0 ELSE Head(l)[1] + LogCount(Tail(l))

\* The sum of the second parts: the pile that recovery would find.
RECURSIVE LogPile(_)
\* An empty log leaves 0; otherwise the first record's change plus the rest.
LogPile(l) == IF l = <<>> THEN 0 ELSE Head(l)[2] + LogPile(Tail(l))

\* ---------------------------------------------------------------------------
\* The start
\* ---------------------------------------------------------------------------

\* Nothing is committed and no transaction has begun.
Init ==
  \* The count is 0: the key is absent.
  /\ count = 0
  \* The pile is empty.
  /\ pile = 0
  \* No transaction has begun.
  /\ phase = [t \in Txns |-> "idle"]
  \* No transaction has seen a count.
  /\ snap = [t \in Txns |-> 0]
  \* No transaction has queued a change.
  /\ steps = [t \in Txns |-> <<>>]
  \* No transaction has made a call.
  /\ calls = [t \in Txns |-> 0]
  \* No savepoint is set.
  /\ mark = [t \in Txns |-> -1]
  \* The log is empty.
  /\ log = <<>>
  \* Nothing is saved.
  /\ saved = [t \in Txns |-> 0]
  \* No rollback yet.
  /\ rolled = "none"
  \* Nobody has been raced.
  /\ raced = [t \in Txns |-> FALSE]
  \* No commit was refused without a race.
  /\ lonely = FALSE

\* ---------------------------------------------------------------------------
\* The transaction
\* ---------------------------------------------------------------------------

\* Transaction t begins: it sees the count as it is now.
Begin(t) ==
  \* It has not begun yet.
  /\ phase[t] = "idle"
  \* It is open from now on.
  /\ phase' = [phase EXCEPT ![t] = "open"]
  \* Its snapshot holds the committed count.
  /\ snap' = [snap EXCEPT ![t] = count]
  \* Nobody has raced it yet.
  /\ raced' = [raced EXCEPT ![t] = FALSE]
  \* This is not a rollback.
  /\ rolled' = "none"
  \* Nothing else changes.
  /\ UNCHANGED <<count, pile, steps, calls, mark, log, saved, lonely>>

\* Transaction t calls bounded_add with n. When the count as it reads it has
\* room, the change is queued; when not, the call is refused and queues
\* nothing, which only uses up one of its calls.
Add(t, n) ==
  \* It is open and may still make a call.
  /\ phase[t] = "open"
  \* It has calls left.
  /\ calls[t] < MaxCalls
  \* One more call made.
  /\ calls' = [calls EXCEPT ![t] = @ + 1]
  \* The early check: queue the change only if it fits as t reads the count.
  /\ steps' = IF Seen(t) + n <= Bound THEN [steps EXCEPT ![t] = Append(@, n)] ELSE steps
  \* This is not a rollback.
  /\ rolled' = "none"
  \* Nothing else changes.
  /\ UNCHANGED <<count, pile, phase, snap, mark, log, saved, raced, lonely>>

\* Transaction t calls bounded_sub with n. When the count as it reads it
\* holds at least n, the change is queued; when not, the call is refused.
Sub(t, n) ==
  \* It is open and may still make a call.
  /\ phase[t] = "open"
  \* It has calls left.
  /\ calls[t] < MaxCalls
  \* One more call made.
  /\ calls' = [calls EXCEPT ![t] = @ + 1]
  \* The early check: queue the change only if the count does not pass zero.
  /\ steps' = IF snap[t] + Net(t) - n >= 0 THEN [steps EXCEPT ![t] = Append(@, 0 - n)] ELSE steps
  \* This is not a rollback.
  /\ rolled' = "none"
  \* Nothing else changes.
  /\ UNCHANGED <<count, pile, phase, snap, mark, log, saved, raced, lonely>>

\* Transaction t sets a savepoint: it keeps its queue's length, and the
\* ghost keeps the queue's net.
Savepoint(t) ==
  \* Savepoints are part of this run.
  /\ Savepoints
  \* It is open and has no savepoint yet.
  /\ phase[t] = "open"
  \* No savepoint is set.
  /\ mark[t] = -1
  \* The mark is the number of changes queued so far.
  /\ mark' = [mark EXCEPT ![t] = Len(steps[t])]
  \* The net of the queue now, kept for the check.
  /\ saved' = [saved EXCEPT ![t] = Net(t)]
  \* This is not a rollback.
  /\ rolled' = "none"
  \* Nothing else changes.
  /\ UNCHANGED <<count, pile, phase, snap, steps, calls, log, raced, lonely>>

\* Transaction t rolls back to its savepoint: the changes queued after it
\* are dropped.
Rollback(t) ==
  \* It is open and a savepoint is set.
  /\ phase[t] = "open"
  \* A savepoint is set.
  /\ mark[t] >= 0
  \* The bug leaves the queue; the real code keeps only the first `mark`.
  /\ steps' = IF Mutant = "RollbackKeeps" THEN steps
              \* The real code keeps the changes queued before the savepoint.
              ELSE [steps EXCEPT ![t] = SubSeq(@, 1, mark[t])]
  \* The savepoint is used up.
  /\ mark' = [mark EXCEPT ![t] = -1]
  \* The check is armed for t.
  /\ rolled' = t
  \* Nothing else changes.
  /\ UNCHANGED <<count, pile, phase, snap, calls, log, saved, raced, lonely>>

\* ---------------------------------------------------------------------------
\* The commit, in its turn of the ordered step
\* ---------------------------------------------------------------------------

\* The count the commit of t decides from: the committed count. The bug uses
\* the count t began with.
Held(t) == IF Mutant = "FromSnapshot" THEN snap[t] ELSE count

\* Whether the commit of t is refused for the bound: its net change is an
\* increase and the sum passes the bound. The bug never refuses here.
OverBound(t) == Mutant # "EarlyOnly" /\ Net(t) > 0 /\ Held(t) + Net(t) > Bound

\* Whether the commit of t is refused because the count would pass zero.
\* The bug clamps at zero and commits.
UnderZero(t) == Mutant # "ClampAtZero" /\ Held(t) + Net(t) < 0

\* The count the commit of t writes. Only the clamping bug needs the guard.
NewCount(t) == IF Held(t) + Net(t) < 0 THEN 0 ELSE Held(t) + Net(t)

\* The records the commit of t adds to the log: one, holding the count's
\* change and the pile's. The bug writes the pile first and the count in a
\* record of its own.
Records(t) ==
  \* The bug: two records, so a crash can keep the first without the second.
  IF Mutant = "SeparateRecords"
  \* First the pile's change alone, then the count's change alone.
  THEN <<<<0, Net(t)>>, <<NewCount(t) - count, 0>>>>
  \* The real code: both in one record.
  ELSE <<<<NewCount(t) - count, Net(t)>>>>

\* Transaction t commits and is accepted: the count and the pile change
\* together, in one record, and every other open transaction has been raced.
CommitAccepted(t) ==
  \* It is open.
  /\ phase[t] = "open"
  \* Neither refusal applies.
  /\ ~OverBound(t)
  \* The count does not pass zero.
  /\ ~UnderZero(t)
  \* It is done.
  /\ phase' = [phase EXCEPT ![t] = "done"]
  \* The count is what the turn decided.
  /\ count' = NewCount(t)
  \* The pile takes the transaction's net change with it.
  /\ pile' = pile + Net(t)
  \* The commit's record, or records, go on the log.
  /\ log' = log \o Records(t)
  \* Every other open transaction has now been raced, if the count moved.
  /\ raced' = [u \in Txns |-> IF u # t /\ phase[u] = "open" /\ Net(t) # 0 THEN TRUE ELSE raced[u]]
  \* This is not a rollback.
  /\ rolled' = "none"
  \* Nothing else changes.
  /\ UNCHANGED <<snap, steps, calls, mark, saved, lonely>>

\* Transaction t commits and is refused: nothing of it is applied. The ghost
\* notes a refusal for the bound that no other commit explains.
CommitRefused(t) ==
  \* It is open.
  /\ phase[t] = "open"
  \* One of the two refusals applies.
  /\ OverBound(t) \/ UnderZero(t)
  \* It is done.
  /\ phase' = [phase EXCEPT ![t] = "done"]
  \* A refusal for the bound with nobody having changed the count since t began.
  /\ lonely' = (lonely \/ (OverBound(t) /\ ~raced[t]))
  \* This is not a rollback.
  /\ rolled' = "none"
  \* Nothing else changes: no count, no pile, no record.
  /\ UNCHANGED <<count, pile, snap, steps, calls, mark, log, saved, raced>>

\* Transaction t ends without committing: it is rolled back, dropped, or
\* fails validation. Nothing of it is applied.
Abort(t) ==
  \* It is open.
  /\ phase[t] = "open"
  \* It is done.
  /\ phase' = [phase EXCEPT ![t] = "done"]
  \* The bug applies its change to the count all the same.
  /\ count' = IF Mutant = "CountsAborted" /\ count + Net(t) \in 0..Bound THEN count + Net(t)
              \* The real code leaves the count alone.
              ELSE count
  \* This is not a rollback to a savepoint.
  /\ rolled' = "none"
  \* Nothing else changes.
  /\ UNCHANGED <<pile, snap, steps, calls, mark, log, saved, raced, lonely>>

\* Transaction t commits, and the writes it counts are ones another commit
\* made since t began: two drains deleted the same entries, or two writers
\* put the same entry. Its writes store what their keys already hold, so
\* they change nothing. The real code makes that a conflict for a commit
\* that changes a count: nothing of t is applied. Either bug lets the writes
\* through as the real code does for a commit with no count, ElidesCounted
\* because the bytes are the same and ExemptsCounted because the keys are
\* declared content-addressed, and the count moves alone.
CommitRepeat(t) ==
  \* It is open.
  /\ phase[t] = "open"
  \* Another commit changed the count, and so wrote, since t began.
  /\ raced[t]
  \* It changes the count: a commit with no count change is not this step.
  /\ Net(t) # 0
  \* It is done.
  /\ phase' = [phase EXCEPT ![t] = "done"]
  \* The bug applies the change to the count when the decision accepts it.
  /\ count' = IF Mutant \in {"ElidesCounted", "ExemptsCounted"} /\ ~OverBound(t) /\ ~UnderZero(t)
              \* The decision accepted it: the count moves.
              THEN NewCount(t)
              \* The real code conflicts and leaves the count alone.
              ELSE count
  \* This is not a rollback.
  /\ rolled' = "none"
  \* Nothing else changes: the pile is as the other commit left it.
  /\ UNCHANGED <<pile, snap, steps, calls, mark, log, saved, raced, lonely>>

\* Any one step.
Next ==
  \* Some transaction takes a step.
  \E t \in Txns :
    \* It begins.
    \/ Begin(t)
    \* It adds some size.
    \/ \E n \in Sizes : Add(t, n)
    \* It subtracts some size.
    \/ \E n \in Sizes : Sub(t, n)
    \* It sets a savepoint.
    \/ Savepoint(t)
    \* It rolls back to it.
    \/ Rollback(t)
    \* Its commit is accepted.
    \/ CommitAccepted(t)
    \* Its commit is refused.
    \/ CommitRefused(t)
    \* Its commit repeats writes another commit made.
    \/ CommitRepeat(t)
    \* It ends without committing.
    \/ Abort(t)

\* Every run starts in Init and takes steps of Next.
Spec == Init /\ [][Next]_vars

\* ---------------------------------------------------------------------------
\* The promises
\* ---------------------------------------------------------------------------

\* Every variable holds the kind of value its comment says.
TypeOK ==
  \* Each phase is one of the three.
  /\ \A t \in Txns : phase[t] \in {"idle", "open", "done"}
  \* Each mark is -1 or a length the queue can have had.
  /\ \A t \in Txns : mark[t] \in -1..MaxCalls
  \* Each queue holds at most MaxCalls changes.
  /\ \A t \in Txns : Len(steps[t]) <= MaxCalls
  \* The ghost flag is a boolean.
  /\ lonely \in BOOLEAN

\* Promise: the count never passes the bound, however the transactions
\* interleave.
INV_Bound ==
  \* The committed count is between 0 and the bound.
  count \in 0..Bound

\* Promise: the count is the size of the pile. No change of a transaction
\* that did not commit is counted, no committed change is lost, and no
\* count is bent to fit.
INV_CountIsPile ==
  \* The two committed numbers agree.
  count = pile

\* Promise: right after a rollback to a savepoint, the transaction's queued
\* net is what it was at the savepoint.
INV_RollbackRestores ==
  \* Just after a rollback of some transaction, its net is the saved one.
  rolled # "none" => Net(rolled) = saved[rolled]

\* Promise: whatever first part of the log a crash keeps, the count and the
\* pile it holds agree, because a commit's count and its other writes are one
\* record.
INV_CrashAtomic ==
  \* For every prefix of the log, the recovered count is the recovered pile.
  \A k \in 0..Len(log) : LogCount(SubSeq(log, 1, k)) = LogPile(SubSeq(log, 1, k))

\* Promise: a commit is refused for the bound only when another commit
\* changed the count after its transaction began. A transaction that was
\* told "fine" at each call, and that nobody raced, commits.
INV_RefusedOnlyAfterARace ==
  \* No refusal for the bound happened without a race.
  ~lonely

====
