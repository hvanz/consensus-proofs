------------------------- MODULE SimplexAsyncEffects -------------------------
(***************************************************************************)
(* The effect of each step of the Async level on the variables. This       *)
(* module has no safety result. Its lemmas give each step as equations     *)
(* between the new values and the old values, and the proofs of the        *)
(* invariants use them. It follows the Lean file Safety/Effects.lean.      *)
(***************************************************************************)
EXTENDS SimplexAsync, TLAPS

\* The messages that p multicasts in step 3 when the proposal m passes the
\* checks.
CheckMsgs(p, m) == {VoteMsg(MkVote(p, m.h, LastD(m.chain)))}

\* The message that p multicasts in step 2 when its timer fires.
TimerMsgs(p) == {VoteMsg(MkVote(p, iteration[p], Dummy(iteration[p])))}

\* The messages that p multicasts in a step of NextIteration with the chains
\* c and c2.
NextMsgs(p, c, c2) ==
  {Notarized(p, c, VotesFor(view[p], c))}
  \cup (IF timerFired[p] THEN {} ELSE {Finalize(p, iteration[p])})
  \cup (IF p = Leader[iteration[p] + 1] THEN {NewProposal(p, c2)} ELSE {})

LEMMA CheckProposalEffect ==
  ASSUME NEW p, NEW m, CheckProposal(p, m)
  PROVE  /\ CheckProposalGuard(p, m)
         /\ checkedProposal' = [checkedProposal EXCEPT ![p] = TRUE]
         /\ iteration' = iteration
         /\ timerFired' = timerFired
         /\ pending' = pending
         /\ ProposalPasses(m.h, m.chain, m.votes) =>
              /\ sent' = SentAfter(CheckMsgs(p, m))
              /\ view' = ViewAfter(p, CheckMsgs(p, m))
         /\ ~ProposalPasses(m.h, m.chain, m.votes) =>
              /\ sent' = sent
              /\ view' = view
BY DEF CheckProposal, CheckMsgs

LEMMA FireTimerEffect ==
  ASSUME NEW p, FireTimer(p)
  PROVE  /\ FireTimerGuard(p)
         /\ timerFired' = [timerFired EXCEPT ![p] = TRUE]
         /\ sent' = SentAfter(TimerMsgs(p))
         /\ view' = ViewAfter(p, TimerMsgs(p))
         /\ iteration' = iteration
         /\ checkedProposal' = checkedProposal
         /\ pending' = pending
BY DEF FireTimer, TimerMsgs

LEMMA NextIterationEffect ==
  ASSUME NEW p, NEW c, NEW c2, NextIteration(p, c, c2)
  PROVE  /\ NextIterationGuard(p, c, c2)
         /\ sent' = SentAfter(NextMsgs(p, c, c2))
         /\ view' = ViewAfter(p, NextMsgs(p, c, c2))
         /\ iteration' = [iteration EXCEPT ![p] = iteration[p] + 1]
         /\ timerFired' = [timerFired EXCEPT ![p] = FALSE]
         /\ checkedProposal' = [checkedProposal EXCEPT ![p] = FALSE]
         /\ pending' = pending
BY DEF NextIteration, NextMsgs

LEMMA DeliverEffect ==
  ASSUME NEW p, Deliver(p)
  PROVE  /\ sent' = sent
         /\ view' = [view EXCEPT ![p] = @ \cup Expand(sent)]
         /\ iteration' = iteration
         /\ timerFired' = timerFired
         /\ checkedProposal' = checkedProposal
         /\ pending' = pending
BY DEF Deliver

LEMMA FaultyStepEffect ==
  ASSUME NEW p, NEW m, NEW c, FaultyStep(p, m, c)
  PROVE  /\ m.sender = p
         /\ NoForgery(m)
         /\ sent' = sent
         /\ view' = [view EXCEPT ![c] = @ \cup Expand({m})]
         /\ iteration' = iteration
         /\ timerFired' = timerFired
         /\ checkedProposal' = checkedProposal
         /\ pending' = pending
BY DEF FaultyStep

LEMMA InputEffect ==
  ASSUME NEW p, NEW tx, Input(p, tx)
  PROVE  /\ sent' = sent
         /\ view' = view
         /\ iteration' = iteration
         /\ timerFired' = timerFired
         /\ checkedProposal' = checkedProposal
BY DEF Input

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
