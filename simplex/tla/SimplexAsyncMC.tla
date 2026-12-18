---------------------------- MODULE SimplexAsyncMC ----------------------------
(***************************************************************************)
(* The safety model of SimplexAsync for TLC (design, Section 5.4): n = 4,  *)
(* f = 1, one transaction, and a bound on the iterations. The honest       *)
(* process p1 is the leader of iteration 1. The faulty process p4 is the   *)
(* leader of iteration 2, and it sends only the messages of a small fixed  *)
(* set. In this set, p4 proposes two blocks for iteration 2. Each block in *)
(* the set has at most one transaction.                                    *)
(***************************************************************************)
EXTENDS SimplexMCBase, TLC

CONSTANT MaxIteration

MCNat == 0..20
MCProcesses == {"p1", "p2", "p3", "p4"}
MCFaulty == {"p4"}
MCTx == {"t1"}

\* The leaders: p1, p4, p2, p3, p1, ...
MCLeader == [h \in Nat |-> CASE h % 4 = 1 -> "p1"
                             [] h % 4 = 2 -> "p4"
                             [] h % 4 = 3 -> "p2"
                             [] OTHER -> "p3"]

\* The blocks of the faulty messages. B1 is the block of the proposal of p1
\* for iteration 1.
B1 == MakeBlock(1, << Genesis >>, << >>)
B2a == MakeBlock(2, << Genesis, B1 >>, << >>)
B2b == MakeBlock(2, << Genesis, B1 >>, << "t1" >>)

\* The votes of the honest processes for B1. A proposal for iteration 2
\* holds them as the notarization of B1. NoForgery lets p4 send such a
\* proposal only after the three votes are in the pool.
S1 == {MkVote(q, 1, B1) : q \in {"p1", "p2", "p3"}}

\* The faulty process p4 proposes two blocks for iteration 2, votes for
\* each block of the set, and sends finalize votes.
MCFaultyMessages(p) ==
  {Propose(p, 2, << Genesis, B1, B2a >>, S1),
   Propose(p, 2, << Genesis, B1, B2b >>, S1)}
  \cup {VoteMsg(MkVote(p, 1, b)) : b \in {B1, Dummy(1)}}
  \cup {VoteMsg(MkVote(p, 2, b)) : b \in {B2a, B2b, Dummy(2)}}
  \cup {Finalize(p, h) : h \in 1..MaxIteration}

\* The bound on the iterations.
MCBound == \A p \in Processes : iteration[p] <= MaxIteration

\* No honest process gets an input. The faulty block B2b holds the
\* transaction, so two honest outputs can still differ.
MCNoInput == pending' = pending

\* The reachability invariant. TLC must report a violation: a run of the
\* model reaches a finalization in the honest view.
MCNoFinalization == ~(\E h \in 1..MaxIteration : HasFinalization(HonestView, h))

=============================================================================
