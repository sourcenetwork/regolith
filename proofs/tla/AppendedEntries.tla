---- MODULE AppendedEntries ----
\* ===========================================================================
\* THE STORY
\* ===========================================================================
\* A commit-ordered log is a numbered list of entries, 1, 2, 3, ... that only
\* grows (CommitOrderedAppend.tla). Transaction::append does not write an
\* entry into the log. It puts the entry on a queue inside the transaction,
\* and the commit later gives the queued entries their positions, one after
\* another, in the order they were queued. Until then the entry has no
\* position, so a read of the log, by position or through the head, never
\* shows it (RepeatableRead.tla, the guard behind
\* MC_DefraLevel_Red_OwnAppendVisible: a reader must never see its own append
\* at a log position).
\*
\* A program that searches inside the transaction still needs to see its own
\* pending entries. Transaction::appended(log) answers that. It reads the
\* transaction's own queue, with no I/O and no read recorded, and returns the
\* entries of that one log, oldest first. It returns entries, never
\* positions, so it opens no way to see an entry at a position.
\*
\* The queue is a chain that is walked newest first.
\* Transaction::with_appended(log) hands the log's entries over in that order,
\* borrowed, for a reader that does not care about order; appended(log)
\* collects them and reverses them. A savepoint remembers how many
\* things the queue held, and a rollback to it drops the newer ones.
\*
\* A transaction can also change its mind. Transaction::withdraw_appended
\* takes appends back before the commit: they then take no position and
\* nothing is written for them. Nothing is ever unlinked from the queue
\* (other threads may be walking it, and the savepoint counts it), so a
\* withdrawal is one more thing put on the queue: a note that names the
\* places of the appends it takes back. A place is an append's number
\* counted from the oldest end of the queue: 1 for the first thing queued, 2
\* for the next. Whoever walks the queue newest first meets the note before
\* the appends it names, and leaves them out. A rollback that drops the note
\* brings its appends back without doing anything else.
\*
\* Tiny example. The transaction appends x to log l1, y to log l2, then z to
\* log l1. appended(l1) is [x, z] and appended(l2) is [y]. The commit gives
\* x and z the next two positions of l1, in that order, and y the next
\* position of l2. If a savepoint was set after x and a rollback came after
\* z, appended(l1) is [x] again.
\*
\* Tiny example with a withdrawal. The transaction appends x (place 1) and z
\* (place 2) to l1, sets a savepoint, and withdraws x: a note naming place 1
\* goes on the queue at place 3. appended(l1) is [z], and a commit now would
\* give z the next position and x none. A rollback to the savepoint drops
\* the note, and appended(l1) is [x, z] again.
\*
\* What can go wrong, and what this model checks cannot happen:
\*   - appended(log) is not the entries the commit numbers for that log, in
\*     the order it numbers them (INV_AppendedIsCommitOrder);
\*   - after a rollback, appended(log) is not what it was at the savepoint
\*     (INV_RollbackRestores);
\*   - before the commit, the log or its head shows a pending entry
\*     (INV_OwnAppendInvisible);
\*   - a withdrawal takes back an append it did not name, or leaves one it
\*     named (INV_WithdrawTakes);
\*   - an append made after a withdrawal is taken back by it too, or brings
\*     a withdrawn append back (INV_AppendAdds);
\*   - the commit gives a withdrawn append a position
\*     (INV_AppendedIsCommitOrder, since appended no longer lists it).
\*
\* The buffer laws for any number of appends and logs are proved in
\* proofs/lean/Regolith/Appended.lean: appended_push_same,
\* appended_push_other, rollback_restores and appended_is_commit_order, and
\* for the withdrawal live_push_append, withdraw_takes_named,
\* withdraw_keeps_unnamed and live_after_rollback. TLC checks them against
\* the commit's own numbering, step by step.
\*
\* WHAT IS MODELLED, and the code each piece mirrors (src/ unless named):
\*   | Model             | Rust                                                |
\*   |-------------------|-----------------------------------------------------|
\*   | buf               | transaction.rs `appends` (OnceLock<Box<TxnBuffer<(),|
\*   |                   | Queued>>>), made by transaction/append.rs:344       |
\*   |                   | appends_buffer; walk_chain_placed visits it newest  |
\*   |                   | first with each place (txn_buffer.rs:523)           |
\*   | an append in buf  | transaction/withdraw.rs:27 Queued::Append           |
\*   | a note in buf     | transaction/withdraw.rs:30 Queued::Withdrawal       |
\*   | PlaceOf(i)        | txn_buffer.rs Node::order, counted here from 1      |
\*   | Taken(i), Live    | transaction/withdraw.rs:62 walk_pending with :39    |
\*   |                   | Owed: the places notes met so far have named        |
\*   | Append            | transaction/append.rs:150 Transaction::append       |
\*   | Appended(l)       | transaction/append.rs:252 Transaction::appended,    |
\*   |                   | the reversal, over :315 Transaction::with_appended, |
\*   |                   | the walk and the head_key filter (newest first)     |
\*   | Withdraw(l, S)    | transaction/withdraw.rs:211                         |
\*   |                   | Transaction::withdraw_appended: S is the places the |
\*   |                   | caller's predicate accepted                         |
\*   | Savepoint, mark   | transaction.rs:1774 set_savepoint, which keeps      |
\*   |                   | append.rs:350 appends_len                           |
\*   | Rollback          | transaction.rs:1802 rollback_to_savepoint, which    |
\*   |                   | calls append.rs:356 truncate_appends                |
\*   | Commit, todo      | transaction/withdraw.rs:79 pending_in_order, then   |
\*   |                   | engine/commit/append.rs:103 AppendOrder::number:    |
\*   |                   | the appends left, taken oldest first                |
\*   | Number, store     | engine/commit/append.rs:136 number_appends: each    |
\*   |                   | append takes the log's next position                |
\*   | Base              | the head each log has when the transaction commits  |
\*   | told, saved,      | ghost: what appended returned at commit, and at the |
\*   |  expect, rolled   | savepoint; no Rust counterpart                      |
\*   | stepped, want     | ghost: the last step's kind, and what appended must |
\*   |                   | return after it; no Rust counterpart                |
\*   | INV_Appended...   | tests/commit_ordered_appended.rs                    |
\*   |                   | after_commit_the_log_positions_follow_the_order_    |
\*   |                   | appended_returned, entries_come_oldest_first        |
\*   | INV_Rollback...   | a_rollback_to_a_savepoint_keeps_only_the_appends_   |
\*   |                   | before_it; tests/commit_ordered_withdraw.rs         |
\*   |                   | a_rollback_to_a_savepoint_before_a_withdrawal_      |
\*   |                   | undoes_it                                           |
\*   | INV_WithdrawTakes | tests/commit_ordered_withdraw.rs                    |
\*   |                   | a_withdrawn_append_takes_no_position_and_writes_    |
\*   |                   | nothing, the_predicate_sees_the_pending_appends_of_ |
\*   |                   | one_log_with_their_once_keys                        |
\*   | INV_AppendAdds    | an_append_made_after_a_withdrawal_is_kept           |
\*
\* WHAT IS LEFT OUT, and why that loses nothing:
\*   - Other transactions: appended reads only this transaction's queue, so
\*     what others do cannot change it. The positions they take move the
\*     numbers (Base), never the order.
\*   - Once keys: a skipped append is listed by appended and gets no
\*     position. The model numbers every append left, which is the case
\*     where the answer and the numbering are comparable one for one; a
\*     skipped entry only removes one position from the numbering. The test
\*     an_append_whose_once_key_the_commit_will_skip_is_still_listed pins it.
\*     A withdrawn append is never handed to the commit, so it cannot write
\*     its once key: a_withdrawn_append_leaves_its_once_key_free_for_a_later_
\*     commit pins that.
\*   - The predicate: withdraw_appended takes the appends its caller's
\*     predicate accepts. The model lets a withdrawal name any non-empty set
\*     of one log's pending appends, which covers every predicate.
\*   - Two threads withdrawing at once: both may name one append, and the
\*     walk takes it once (Owed pops every equal place). The model's notes
\*     name pending appends only; the_commit_numbers_what_the_walk_shows_
\*     oldest_first pins the doubled name.
\*   - Several savepoints: one is enough, because rollback to one drops the
\*     newest appends exactly as the nested ones do, and Lean proves it for
\*     any count (rollback_restores).
\*   - Entry bytes: an entry is a number that is never reused, so two
\*     appends are never confused.
\*
\* CONFIGURATIONS (each GREEN must pass, each RED must break the one promise
\* it names):
\*   MC_AppendedEntries_Green               two logs, up to three appends,
\*                                          one withdrawal, a savepoint
\*                                          and a rollback.
\*   MC_AppendedEntries_Green_Withdrawals   two logs, up to two appends, two
\*                                          withdrawals, a savepoint and a
\*                                          rollback.
\*   MC_AppendedEntries_Red_NewestFirst     the reversal is missing:
\*                                          INV_AppendedIsCommitOrder.
\*   MC_AppendedEntries_Red_OtherLog        entries of other logs are
\*                                          returned too:
\*                                          INV_AppendedIsCommitOrder.
\*   MC_AppendedEntries_Red_RollbackKeeps   a rollback leaves the queue as it
\*                                          is: INV_RollbackRestores.
\*   MC_AppendedEntries_Red_NumbersWithdrawn
\*                                          the commit numbers withdrawn
\*                                          appends too:
\*                                          INV_AppendedIsCommitOrder.
\*   MC_AppendedEntries_Red_NoteOutlivesRollback
\*                                          a rollback drops the newer
\*                                          appends and keeps the newer
\*                                          notes: INV_RollbackRestores.
\*   MC_AppendedEntries_Red_PlaceFromNewest a note names its appends by their
\*                                          distance from the newest end,
\*                                          which the next append shifts:
\*                                          INV_AppendAdds.
\*   MC_AppendedEntries_Red_WithdrawAllLogs a withdrawal for one log takes
\*                                          the pending appends of every
\*                                          log: INV_WithdrawTakes.

\* Numbers, sequences, negative numbers and the size of a set.
EXTENDS Naturals, Integers, Sequences, FiniteSets

\* The fixed inputs of a configuration.
CONSTANTS
  \* "none" for the real code, or the name of one planted bug.
  Mutant,
  \* The logs a transaction can append to.
  Logs,
  \* The most appends one transaction makes, those a rollback drops included.
  MaxApp,
  \* The most withdrawals one transaction makes, those a rollback drops
  \* included.
  MaxWd

\* The bug names this model knows.
ASSUME Mutant \in {"none", "NewestFirst", "OtherLog", "RollbackKeeps", "NumbersWithdrawn",
                   "NoteOutlivesRollback", "PlaceFromNewest", "WithdrawAllLogs"}

\* The state that changes from step to step.
VARIABLES
  \* The transaction's append buffer, newest first: a sequence of triples.
  \* An append is <<log, entry, {}>>; a withdrawal is the note
  \* <<"note", 0, S>>, where S is the set of places it takes back. Mirrors
  \* the chain walk_chain_placed visits, of Queued::Append and
  \* Queued::Withdrawal.
  buf,
  \* The length the buffer had at the savepoint, or -1 while none is set.
  \* Mirrors the mark a savepoint keeps (appends_len).
  mark,
  \* How many withdrawals the transaction has made, which bounds the run.
  \* No Rust counterpart.
  wds,
  \* Where the transaction is: "open" (appending), "numbering" (the commit is
  \* giving positions), or "done". Mirrors the transaction's state.
  phase,
  \* The appends the commit has still to number, oldest first. Mirrors the
  \* queue AppendOrder::number walks.
  todo,
  \* For each log, the entries the commit has numbered, as pairs
  \* <<position, entry>>. Mirrors the puts number_appends makes.
  store,
  \* The next entry id: each append gets a new one, so no two are alike.
  next,
  \* Ghost. What appended returned for each log at the savepoint. No Rust
  \* counterpart.
  saved,
  \* Ghost. Whether the last step was a rollback. No Rust counterpart.
  rolled,
  \* Ghost. What appended(l) must be after that rollback: the saved answers.
  expect,
  \* Ghost. What appended returned for each log at the moment of commit. No
  \* Rust counterpart.
  told,
  \* Ghost. The kind of the last step: "append", "withdraw" or "other". No
  \* Rust counterpart.
  stepped,
  \* Ghost. What appended(l) must be right after an append or a withdrawal,
  \* worked out from the answers just before it. No Rust counterpart.
  want

\* All of them, for "nothing else changes".
vars == <<buf, mark, wds, phase, todo, store, next, saved, rolled, expect, told, stepped, want>>

\* ---------------------------------------------------------------------------
\* Small helpers
\* ---------------------------------------------------------------------------

\* The head each log has before this transaction commits: both start with two
\* entries, so the positions this transaction takes begin at 3.
Base == 2

\* The sequence s read backwards.
Reverse(s) == [i \in 1..Len(s) |-> s[Len(s) - i + 1]]

\* Whether the thing at index i of a buffer b (1 is the newest) is a
\* withdrawal's note, not an append.
IsNote(b, i) == b[i][1] = "note"

\* The place of the thing at index i of a buffer b: its number counted from
\* the oldest end, which later appends do not change. The bug counts from
\* the newest end instead, so every later append shifts it.
PlaceOf(b, i) == IF Mutant = "PlaceFromNewest" THEN i ELSE Len(b) - i + 1

\* The place a note queued now on b writes down for the thing at index i:
\* the place that thing has once the note is in front of it. For the real
\* code that is the place it has already.
NameFor(b, i) == IF Mutant = "PlaceFromNewest" THEN i + 1 ELSE PlaceOf(b, i)

\* Whether the append at index i of b was taken back: some note in front of
\* it, so newer than it, names its place.
Taken(b, i) == \E j \in 1..(i - 1) : IsNote(b, j) /\ PlaceOf(b, i) \in b[j][3]

\* The indexes of the appends of b still pending: appends, not notes, that
\* no note took back. Mirrors what walk_pending hands out.
Live(b) == {i \in 1..Len(b) : ~IsNote(b, i) /\ ~Taken(b, i)}

\* The pending appends of b as a sequence of <<log, entry, {}>>, newest first:
\* b with the notes and the withdrawn appends left out, order kept.
Pending(b) ==
  \* Go through b from the newest, keeping the things at pending indexes.
  LET RECURSIVE From(_)
      \* The pending appends from index i to the oldest end.
      From(i) ==
        \* Past the oldest end there is nothing.
        IF i > Len(b) THEN <<>>
        \* A pending append is kept, in front of the older ones.
        ELSE IF i \in Live(b) THEN <<b[i]>> \o From(i + 1)
        \* A note or a withdrawn append is skipped.
        ELSE From(i + 1)
  \* Start at the newest.
  IN From(1)

\* What Transaction::appended returns for log l out of a buffer b: walk it
\* newest first, keep the pending entries of l, reverse them to oldest first.
AppendedOf(b, l) ==
  \* The pairs the walk keeps: those naming l (the bug keeps them all).
  LET walk == SelectSeq(Pending(b), LAMBDA p: Mutant = "OtherLog" \/ p[1] = l)
      \* Just the entries of those pairs, still newest first.
      entries == [i \in 1..Len(walk) |-> walk[i][2]]
  \* The bug leaves them newest first; the real code reverses them.
  IN IF Mutant = "NewestFirst" THEN entries ELSE Reverse(entries)

\* What Transaction::appended returns for log l now.
Appended(l) == AppendedOf(buf, l)

\* The entries of the appends a note queued now would name by the places in
\* S: what a withdrawal naming S takes back.
EntriesAt(S) == {buf[i][2] : i \in {j \in 1..Len(buf) : NameFor(buf, j) \in S}}

\* A sequence with the members of a set left out, order kept.
Without(seq, gone) == SelectSeq(seq, LAMBDA e: e \notin gone)

\* What the commit gave the log l, as a list of entries in position order.
Numbered(l) == [i \in 1..Len(store[l]) |-> store[l][i][2]]

\* ---------------------------------------------------------------------------
\* The start
\* ---------------------------------------------------------------------------

\* Nothing is queued, nothing is committed.
Init ==
  \* The buffer is empty.
  /\ buf = <<>>
  \* No savepoint.
  \* No savepoint is set.
  /\ mark = -1
  \* No withdrawal has been made.
  /\ wds = 0
  \* The transaction is open.
  /\ phase = "open"
  \* Nothing to number.
  \* No append is left.
  /\ todo = <<>>
  \* Nothing numbered.
  /\ store = [l \in Logs |-> <<>>]
  \* The first entry id is 1.
  /\ next = 1
  \* Nothing saved.
  /\ saved = [l \in Logs |-> <<>>]
  \* No rollback yet.
  /\ rolled = FALSE
  \* Nothing expected.
  /\ expect = [l \in Logs |-> <<>>]
  \* Nothing told.
  /\ told = [l \in Logs |-> <<>>]
  \* No step has been taken.
  /\ stepped = "other"
  \* Nothing is wanted yet.
  /\ want = [l \in Logs |-> <<>>]

\* ---------------------------------------------------------------------------
\* The transaction
\* ---------------------------------------------------------------------------

\* The transaction appends a new entry to log l.
AppendTo(l) ==
  \* It is still open, and has not yet made its last append. The count
  \* includes appends a rollback has dropped, which bounds the whole run.
  /\ phase = "open"
  \* Fewer than the allowed number of appends have been made.
  /\ next <= MaxApp
  \* The new append goes on the front: the front is the newest.
  /\ buf' = <<<<l, next, {}>>>> \o buf
  \* The next entry gets a new id.
  /\ next' = next + 1
  \* This is not a rollback.
  /\ rolled' = FALSE
  \* The check is armed: this step was an append.
  /\ stepped' = "append"
  \* What appended must say now: the new entry last for l, and for every
  \* other log what it said before.
  /\ want' = [m \in Logs |-> IF m = l THEN Appended(m) \o <<next>> ELSE Appended(m)]
  \* Nothing else changes.
  /\ UNCHANGED <<mark, wds, phase, todo, store, saved, expect, told>>

\* The transaction withdraws the appends at the places in S, all of them
\* pending appends of log l: a note naming S goes on the front of the
\* queue, and nothing is removed.
Withdraw(l, S) ==
  \* It is still open.
  /\ phase = "open"
  \* Fewer than the allowed number of withdrawals have been made.
  /\ wds < MaxWd
  \* The caller's predicate accepted at least one append: a call that takes
  \* nothing puts no note on the queue.
  /\ S # {}
  \* Every place named holds a pending append of l (the bug takes the
  \* pending appends of every log).
  /\ \A s \in S : \E i \in Live(buf) :
        \* The note writes this append down as s.
        /\ NameFor(buf, i) = s
        \* That append names l, or the bug does not care.
        /\ (Mutant = "WithdrawAllLogs" \/ buf[i][1] = l)
  \* The note goes on the front: it is the newest thing.
  /\ buf' = <<<<"note", 0, S>>>> \o buf
  \* One more withdrawal made.
  /\ wds' = wds + 1
  \* This is not a rollback.
  /\ rolled' = FALSE
  \* The check is armed: this step was a withdrawal.
  /\ stepped' = "withdraw"
  \* What appended must say now: for l, what it said before without the
  \* entries at the named places; for every other log, what it said before.
  /\ want' = [m \in Logs |->
               IF m = l THEN Without(Appended(m), EntriesAt(S)) ELSE Appended(m)]
  \* Nothing else changes.
  /\ UNCHANGED <<mark, phase, todo, store, next, saved, expect, told>>

\* The transaction sets a savepoint: it keeps the buffer's length and what
\* appended returns now.
Savepoint ==
  \* It is open and has no savepoint yet.
  /\ phase = "open"
  \* No savepoint is set.
  /\ mark = -1
  \* The mark is the number of things queued so far, appends and notes.
  /\ mark' = Len(buf)
  \* What appended returns for each log, kept for the check.
  /\ saved' = [l \in Logs |-> Appended(l)]
  \* This is not a rollback.
  /\ rolled' = FALSE
  \* This is neither an append nor a withdrawal.
  /\ stepped' = "other"
  \* Nothing else changes.
  /\ UNCHANGED <<buf, wds, phase, todo, store, next, expect, told, want>>

\* The transaction rolls back to its savepoint: the appends and notes made
\* after it are the newest, at the front, and are dropped.
Rollback ==
  \* It is open and a savepoint is set.
  /\ phase = "open"
  \* A savepoint is set.
  /\ mark >= 0
  \* The bug leaves the buffer; the real code keeps only the oldest `mark`.
  /\ buf' = IF Mutant = "RollbackKeeps" THEN buf
            \* Another bug drops the newer appends and keeps the newer notes.
            ELSE IF Mutant = "NoteOutlivesRollback"
              \* The notes among the newer things stay in front of the oldest `mark`.
              THEN SelectSeq(SubSeq(buf, 1, Len(buf) - mark), LAMBDA p: p[1] = "note")
                   \o SubSeq(buf, Len(buf) - mark + 1, Len(buf))
            \* The real code keeps the oldest `mark` things, the tail of the newest-first buffer.
            ELSE SubSeq(buf, Len(buf) - mark + 1, Len(buf))
  \* The savepoint is used up.
  /\ mark' = -1
  \* The check is armed: appended must now give the saved answers.
  /\ rolled' = TRUE
  \* The expected answers are the saved ones.
  /\ expect' = saved
  \* This is neither an append nor a withdrawal.
  /\ stepped' = "other"
  \* Nothing else changes.
  /\ UNCHANGED <<wds, phase, todo, store, next, saved, told, want>>

\* ---------------------------------------------------------------------------
\* The commit
\* ---------------------------------------------------------------------------

\* The commit begins: it takes the pending appends oldest first, the order
\* it numbers in, and the ghost notes what appended said just before.
BeginCommit ==
  \* The transaction is open.
  /\ phase = "open"
  \* The commit is giving positions now.
  /\ phase' = "numbering"
  \* The queue is the pending appends read oldest first. The bug hands
  \* over every append, the withdrawn ones too.
  /\ todo' = IF Mutant = "NumbersWithdrawn"
             \* The bug: every append, whether a note took it back or not.
             THEN Reverse(SelectSeq(buf, LAMBDA p: p[1] # "note"))
             \* The real code leaves out what was withdrawn.
             ELSE Reverse(Pending(buf))
  \* What appended returned for each log at this moment.
  /\ told' = [l \in Logs |-> Appended(l)]
  \* This is neither an append nor a withdrawal.
  /\ stepped' = "other"
  \* Nothing else changes.
  /\ UNCHANGED <<buf, mark, wds, store, next, saved, rolled, expect, want>>

\* The commit numbers the next queued append: it takes the log's next
\* position, one past the newest.
Number ==
  \* The commit is numbering and appends remain.
  /\ phase = "numbering"
  \* At least one append is left.
  /\ todo # <<>>
  \* The first append's log takes the next position with that entry.
  /\ store' = [store EXCEPT ![Head(todo)[1]] =
                 Append(@, <<Base + Len(@) + 1, Head(todo)[2]>>)]
  \* That append is done.
  /\ todo' = Tail(todo)
  \* Nothing else changes.
  /\ UNCHANGED <<buf, mark, wds, phase, next, saved, rolled, expect, told, stepped, want>>

\* Every append is numbered: the commit is over.
Finish ==
  \* The commit is numbering and nothing remains.
  /\ phase = "numbering"
  \* No append is left.
  /\ todo = <<>>
  \* The transaction is done.
  /\ phase' = "done"
  \* Nothing else changes.
  /\ UNCHANGED <<buf, mark, wds, todo, store, next, saved, rolled, expect, told, stepped, want>>

\* Any one step.
Next ==
  \* Append to some log.
  \/ \E l \in Logs : AppendTo(l)
  \* Withdraw some of one log's appends: any set of places a predicate
  \* could accept.
  \/ \E l \in Logs : \E S \in SUBSET (1..(MaxApp + MaxWd)) : Withdraw(l, S)
  \* Set a savepoint.
  \/ Savepoint
  \* Roll back to it.
  \/ Rollback
  \* Start the commit.
  \/ BeginCommit
  \* Number one append.
  \/ Number
  \* End the commit.
  \/ Finish

\* Every run starts in Init and takes steps of Next.
Spec == Init /\ [][Next]_vars

\* ---------------------------------------------------------------------------
\* The promises
\* ---------------------------------------------------------------------------

\* Every variable holds the kind of value its comment says.
TypeOK ==
  \* The phase is one of the three.
  /\ phase \in {"open", "numbering", "done"}
  \* The mark is -1 or a length the buffer can have had.
  /\ mark \in -1..(MaxApp + MaxWd)
  \* The buffer is a sequence of at most MaxApp appends and MaxWd notes.
  /\ Len(buf) <= MaxApp + MaxWd
  \* At most MaxWd withdrawals were made.
  /\ wds \in 0..MaxWd
  \* The ghost flag is a boolean.
  /\ rolled \in BOOLEAN
  \* The last step's kind is one of the three.
  /\ stepped \in {"append", "withdraw", "other"}

\* Promise: before the commit gives positions, nothing at a log position or
\* behind a head shows a pending entry, because the log holds only what it
\* held when the transaction began. appended gives entries, not positions.
INV_OwnAppendInvisible ==
  \* While the transaction is open, no log has a numbered entry.
  phase = "open" => \A l \in Logs : store[l] = <<>>

\* Promise: appended(l), asked just before the commit, is exactly the entries
\* the commit then numbered for l, in the order it numbered them, at
\* consecutive positions from the head up.
INV_AppendedIsCommitOrder ==
  \* Once the commit is over, for each log:
  phase = "done" => \A l \in Logs :
    \* The answer equals the numbered entries,
    /\ told[l] = Numbered(l)
    \* and they sit at the positions Base + 1, Base + 2, ...
    /\ \A i \in 1..Len(store[l]) : store[l][i][1] = Base + i

\* Promise: right after a rollback to a savepoint, appended gives for every
\* log what it gave at the savepoint: the appends made since are gone, and
\* the appends a withdrawal made since took back are pending again.
INV_RollbackRestores ==
  \* Just after a rollback, for each log:
  rolled => \A l \in Logs : Appended(l) = expect[l]

\* Promise: right after a withdrawal, appended gives for its log what it gave
\* before without the entries the withdrawal named, in the same order, and
\* for every other log exactly what it gave before.
INV_WithdrawTakes ==
  \* Just after a withdrawal, for each log:
  stepped = "withdraw" => \A l \in Logs : Appended(l) = want[l]

\* Promise: right after an append, appended gives for its log what it gave
\* before with the new entry last, and for every other log what it gave
\* before: an earlier withdrawal neither takes the new append back nor lets
\* go of one it took.
INV_AppendAdds ==
  \* Just after an append, for each log:
  stepped = "append" => \A l \in Logs : Appended(l) = want[l]

====
