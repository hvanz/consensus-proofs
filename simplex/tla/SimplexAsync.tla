---------------------------- MODULE SimplexAsync ----------------------------
(***************************************************************************)
(* The Async level of the Simplex model: no clock, a timer can fire at     *)
(* any time, and a delivery has no deadline (design, Sections 2.1 to 2.8). *)
(*                                                                         *)
(* This module copies the Lean files Core/Types.lean and Async/Spec.lean.  *)
(* The names are those of Section 7.2 of the design. The numbers of the    *)
(* steps are those of Figure 1 of the paper (Chan and Pass, TCC 2023).     *)
(*                                                                         *)
(* The signatures and the hash function are symbolic. Each message has     *)
(* the name of its sender, and a block holds its parent chain itself.      *)
(*                                                                         *)
(* A chain is a TLA+ sequence. Position i of the paper (b_0 is at          *)
(* position 0) is the element At(c, i) = c[i+1].                           *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
  Processes,  \* the processes
  Faulty,     \* the faulty processes, fixed before the run
  Leader,     \* Leader[h] is the leader of iteration h
  Tx          \* the transactions

\* The configuration of Core/Types.lean. Leader has no other constraint: a
\* property of the schedule is a hypothesis of a theorem.
ASSUME ConfigAssumption ==
  /\ IsFiniteSet(Processes)
  /\ Faulty \subseteq Processes
  /\ 3 * Cardinality(Faulty) < Cardinality(Processes)
  /\ \A h \in Nat : Leader[h] \in Processes

Honest == Processes \ Faulty

\* A quorum is a set of processes Q with 3|Q| >= 2n. This is the
\* ">= 2n/3 unique processes" of the paper.
IsQuorum(Q) ==
  /\ Q \subseteq Processes
  /\ 2 * Cardinality(Processes) <= 3 * Cardinality(Q)

(***************************************************************************)
(* Blocks and blockchains                                                  *)
(***************************************************************************)

\* A block is the genesis block b_0, the dummy block bot_h, or a block of
\* height h with its parent chain and a list of transactions. All blocks
\* have the same record fields, so that TLC can compare any two of them.
Genesis == [kind |-> "genesis", h |-> 0, parent |-> << >>, txs |-> << >>]
Dummy(h) == [kind |-> "dummy", h |-> h, parent |-> << >>, txs |-> << >>]
MakeBlock(h, parent, txs) ==
  [kind |-> "block", h |-> h, parent |-> parent, txs |-> txs]

\* The blocks of S, and the blocks with a parent chain of blocks of S. The
\* blocks with a parent chain are a set of records. The set of the values
\* of MakeBlock for all arguments has the same elements, but the provers
\* of tlapm cannot process it. The set S is the argument of an operator,
\* because TLC evaluates an argument once. If the definition of BlocksOfDepth
\* named the previous depth twice, the time of TLC would double for each
\* depth.
BlocksNext(S) ==
  S \cup [kind : {"block"}, h : Nat, parent : Seq(S), txs : Seq(Tx)]

\* BlocksOfDepth[d] holds the blocks whose parent chains nest at most d
\* times. Block is the set of all blocks, as the Lean inductive type.
BlocksOfDepth[d \in Nat] ==
  IF d = 0 THEN {Genesis} \cup {Dummy(h) : h \in Nat}
  ELSE BlocksNext(BlocksOfDepth[d - 1])
Block == UNION {BlocksOfDepth[d] : d \in Nat}

\* The chains: the lists of blocks.
Chain == Seq(Block)

\* The block at position i of the chain c.
At(c, i) == c[i + 1]

\* The first i blocks of the chain c.
Take(c, i) == SubSeq(c, 1, i)

\* The last block of a chain, or b_0 for the empty chain (getLastD in Lean).
LastD(c) == IF c = << >> THEN Genesis ELSE c[Len(c)]

\* The transactions of a block. The genesis block and the dummy blocks have
\* none.
BlockTxs(b) == b.txs

\* The block b can be at position i of the chain c: b_0 at position 0, and
\* bot_i or a block (i, b_0 ... b_{i-1}, txs) at position i >= 1.
FitsAt(c, i, b) ==
  CASE b.kind = "genesis" -> i = 0
    [] b.kind = "dummy"   -> b.h = i /\ i # 0
    [] b.kind = "block"   -> b.h = i /\ i # 0 /\ b.parent = Take(c, i)

\* A blockchain is a list b_0, ..., b_h, where b_0 is the genesis block, and
\* each block b_i with 1 <= i <= h is bot_i or a block (i, b_0 ... b_{i-1},
\* txs). Its height is its length minus one.
IsBlockchain(c) ==
  /\ c # << >>
  /\ \A i \in 0..(Len(c) - 1) : FitsAt(c, i, At(c, i))

\* linearize(b_0, ..., b_h) is the concatenation of the transaction lists of
\* the blocks. The function lin gives the concatenation for the first i
\* blocks of c. The operator uses a recursive function and not a RECURSIVE
\* declaration, because tlapm cannot process the declaration.
Linearize(c) ==
  LET lin[i \in 0..Len(c)] ==
        IF i = 0 THEN << >> ELSE lin[i - 1] \o BlockTxs(c[i])
  IN lin[Len(c)]

\* The set of the elements of a sequence.
Range(s) == {s[i] : i \in DOMAIN s}

(***************************************************************************)
(* Messages                                                                *)
(***************************************************************************)

\* A vote <vote, h, b> with its sender. The block b can be bot_h.
Vote == [sender : Processes, h : Nat, block : Block]

\* There are four kinds of messages (design, Section 2.4). A proposal and a
\* forwarded chain hold a set of votes: the votes of the notarizations of
\* the chain. All messages have the same record fields.
Propose(p, h, chain, S) ==
  [type |-> "propose", sender |-> p, h |-> h, block |-> Genesis,
   chain |-> chain, votes |-> S]
VoteMsg(v) ==
  [type |-> "vote", sender |-> v.sender, h |-> v.h, block |-> v.block,
   chain |-> << >>, votes |-> {}]
Finalize(p, h) ==
  [type |-> "finalize", sender |-> p, h |-> h, block |-> Genesis,
   chain |-> << >>, votes |-> {}]
Notarized(p, chain, S) ==
  [type |-> "notarized", sender |-> p, h |-> 0, block |-> Genesis,
   chain |-> chain, votes |-> S]

\* The vote record of the vote <vote, h, b> from q.
MkVote(q, h, b) == [sender |-> q, h |-> h, block |-> b]

\* The set of all messages.
Message ==
  {Propose(p, h, c, S) : p \in Processes, h \in Nat, c \in Chain, S \in SUBSET Vote}
  \cup {VoteMsg(v) : v \in Vote}
  \cup {Finalize(p, h) : p \in Processes, h \in Nat}
  \cup {Notarized(p, c, S) : p \in Processes, c \in Chain, S \in SUBSET Vote}

\* The votes inside a message: the set S of a proposal or of a forwarded
\* chain, and the empty set for the other messages.
Inner(m) == m.votes

\* This operator adds to a set of messages the votes inside them. A view
\* holds the votes inside each message that it holds (design, Section 2.5).
Expand(M) == M \cup {VoteMsg(v) : v \in UNION {Inner(m) : m \in M}}

(***************************************************************************)
(* Notarizations and finalizations                                         *)
(***************************************************************************)

\* A notarization for the block b of height h in the set of messages M is a
\* set of votes <vote, h, b> in M whose senders are a quorum.
HasNotarization(M, h, b) ==
  \E Q \in SUBSET Processes :
    IsQuorum(Q) /\ \A q \in Q : VoteMsg(MkVote(q, h, b)) \in M

\* A notarization for the block b of height h in the set of votes S of a
\* message.
HasNotarizationIn(S, h, b) ==
  \E Q \in SUBSET Processes :
    IsQuorum(Q) /\ \A q \in Q : MkVote(q, h, b) \in S

\* A notarized blockchain in M is a blockchain b_0, ..., b_h such that M has
\* a notarization for each of b_1, ..., b_h.
NotarizedChain(M, c) ==
  /\ IsBlockchain(c)
  /\ \A i \in 1..(Len(c) - 1) : HasNotarization(M, i, At(c, i))

\* A finalization for height h in M is a set of finalize votes
\* <finalize, h> in M whose senders are a quorum.
HasFinalization(M, h) ==
  \E Q \in SUBSET Processes :
    IsQuorum(Q) /\ \A q \in Q : Finalize(q, h) \in M

\* A finalized blockchain in M is the genesis block alone, or a notarized
\* blockchain of height h >= 1 such that M also has a finalization for h.
FinalizedChain(M, c) ==
  \/ c = << Genesis >>
  \/ /\ NotarizedChain(M, c)
     /\ 2 <= Len(c)
     /\ HasFinalization(M, Len(c) - 1)

\* The outputs of a view are the linearizations of the finalized blockchains
\* in it (design, Section 2.5).
Outputs(M) == {Linearize(c) : c \in {c \in Chain : FinalizedChain(M, c)}}

\* The votes in M for the blocks b_1, ..., b_h of the chain c: the set S of
\* a forwarded chain or of a proposal.
VotesFor(M, c) ==
  {MkVote(m.sender, m.h, m.block) :
     m \in {m \in M : /\ m.type = "vote"
                      /\ 1 <= m.h
                      /\ m.h < Len(c)
                      /\ At(c, m.h) = m.block}}

\* A proposal <propose, h, b_0, ..., b_h, S> passes the checks of step 3:
\* b_h # bot_h, b_0, ..., b_h is a blockchain, and S has a notarization for
\* each of b_1, ..., b_{h-1}.
ProposalPasses(h, chain, S) ==
  /\ IsBlockchain(chain)
  /\ Len(chain) = h + 1
  /\ LastD(chain) # Dummy(h)
  /\ \A i \in 1..(Len(chain) - 1) : i < h => HasNotarizationIn(S, i, At(chain, i))

\* The proposal of L_1 in the initial state: the parent chain b_0 and a
\* block with no transactions.
InitProposal ==
  Propose(Leader[1], 1, << Genesis, MakeBlock(1, << Genesis >>, << >>) >>, {})

(***************************************************************************)
(* State                                                                   *)
(***************************************************************************)

VARIABLES
  iteration,        \* the current iteration of each process
  timerFired,       \* the timer of the current iteration fired
  checkedProposal,  \* the process checked a proposal in its iteration
  pending,          \* the pending transactions, with no duplicates
  view,             \* the messages that a process sent or received
  sent              \* the pool: each message that an honest process sent

vars == <<iteration, timerFired, checkedProposal, pending, view, sent>>

\* The initial state. Each process is in iteration 1, its two flags are
\* false, and it has no pending transactions. If L_1 is honest, it
\* multicasts its proposal for iteration 1 in the initial state.
Init ==
  /\ iteration = [p \in Processes |-> 1]
  /\ timerFired = [p \in Processes |-> FALSE]
  /\ checkedProposal = [p \in Processes |-> FALSE]
  /\ pending = [p \in Processes |-> << >>]
  /\ view = [p \in Processes |->
               IF p = Leader[1] /\ p \in Honest THEN {InitProposal} ELSE {}]
  /\ sent = IF Leader[1] \in Honest THEN {InitProposal} ELSE {}

(***************************************************************************)
(* Guards                                                                  *)
(***************************************************************************)

\* The guard of step 3: p did not check a proposal in its iteration h, and m
\* is a proposal <propose, h, b_0, ..., b_h, S> from L_h in the view of p.
CheckProposalGuard(p, m) ==
  /\ ~checkedProposal[p]
  /\ m \in view[p]
  /\ m.type = "propose"
  /\ m.sender = Leader[iteration[p]]
  /\ m.h = iteration[p]

\* The guard of step 2 in Async: the timer of the iteration of p did not
\* fire.
FireTimerGuard(p) == ~timerFired[p]

\* The guard of step 4: c is a notarized blockchain of height h in the view
\* of p, where h is the iteration of p. If p is L_{h+1}, c2 is also a
\* notarized blockchain of height h in its view.
NextIterationGuard(p, c, c2) ==
  /\ NotarizedChain(view[p], c)
  /\ Len(c) = iteration[p] + 1
  /\ p = Leader[iteration[p] + 1] =>
       /\ NotarizedChain(view[p], c2)
       /\ Len(c2) = iteration[p] + 1

\* A faulty message does not forge: each vote inside it with an honest
\* sender is in the pool.
NoForgery(m) ==
  \A v \in Inner(m) : v.sender \in Honest => VoteMsg(v) \in sent

(***************************************************************************)
(* Steps                                                                   *)
(***************************************************************************)

\* A multicast by an honest process p adds the messages of the set ms to
\* the pool and to the view of p. These operators give the new values of
\* sent and view; ms is the set of the messages of one step.
SentAfter(ms) == sent \cup ms
ViewAfter(p, ms) == [view EXCEPT ![p] = @ \cup Expand(ms)]

\* The new block of the leader p for iteration h+1 on the parent chain c2:
\* each pending transaction of p that is not in c2, in the order of the
\* pending list.
NewBlock(p, c2) ==
  MakeBlock(iteration[p] + 1, c2,
            SelectSeq(pending[p], LAMBDA tx : tx \notin Range(Linearize(c2))))

\* The proposal of the leader p for iteration h+1 on the parent chain c2.
\* Its set S holds the votes in the view of p for the blocks of c2.
NewProposal(p, c2) ==
  Propose(p, iteration[p] + 1, c2 \o << NewBlock(p, c2) >>, VotesFor(view[p], c2))

\* Step 3. checkedProposal[p] becomes true. If the proposal passes the
\* checks, p multicasts a vote for its last block.
CheckProposal(p, m) ==
  /\ CheckProposalGuard(p, m)
  /\ checkedProposal' = [checkedProposal EXCEPT ![p] = TRUE]
  /\ IF ProposalPasses(m.h, m.chain, m.votes)
       THEN LET ms == {VoteMsg(MkVote(p, m.h, LastD(m.chain)))} IN
            /\ sent' = SentAfter(ms)
            /\ view' = ViewAfter(p, ms)
       ELSE UNCHANGED <<sent, view>>
  /\ UNCHANGED <<iteration, timerFired, pending>>

\* Step 2, when the timer fires: p multicasts <vote, h, bot_h>.
FireTimer(p) ==
  /\ FireTimerGuard(p)
  /\ timerFired' = [timerFired EXCEPT ![p] = TRUE]
  /\ LET ms == {VoteMsg(MkVote(p, iteration[p], Dummy(iteration[p])))} IN
     /\ sent' = SentAfter(ms)
     /\ view' = ViewAfter(p, ms)
  /\ UNCHANGED <<iteration, checkedProposal, pending>>

\* Step 4 for h, then steps 1 and 2 for h+1, in one step:
\* 1. p multicasts <notarized, c, S>;
\* 2. if its timer of h did not fire, p multicasts <finalize, h>;
\* 3. p enters h+1, its timer of h+1 starts, and its two flags become false;
\* 4. if p is L_{h+1}, it multicasts a proposal for h+1 with the parent
\*    chain c2.
\* All messages of the step read the state before the step, as in Lean.
NextIteration(p, c, c2) ==
  /\ NextIterationGuard(p, c, c2)
  /\ LET h == iteration[p]
         ms == {Notarized(p, c, VotesFor(view[p], c))}
               \cup (IF timerFired[p] THEN {} ELSE {Finalize(p, h)})
               \cup (IF p = Leader[h + 1] THEN {NewProposal(p, c2)} ELSE {})
     IN /\ sent' = SentAfter(ms)
        /\ view' = ViewAfter(p, ms)
        /\ iteration' = [iteration EXCEPT ![p] = h + 1]
        /\ timerFired' = [timerFired EXCEPT ![p] = FALSE]
        /\ checkedProposal' = [checkedProposal EXCEPT ![p] = FALSE]
  /\ UNCHANGED pending

\* The process p receives each message of the pool that it did not receive.
Deliver(p) ==
  /\ view' = [view EXCEPT ![p] = @ \cup Expand(sent)]
  /\ UNCHANGED <<iteration, timerFired, checkedProposal, pending, sent>>

\* The faulty process p sends the message m to the honest process c only.
FaultyStep(p, m, c) ==
  /\ m.sender = p
  /\ NoForgery(m)
  /\ view' = [view EXCEPT ![c] = @ \cup Expand({m})]
  /\ UNCHANGED <<iteration, timerFired, checkedProposal, pending, sent>>

\* The environment adds the transaction tx to the pending transactions of
\* the process p.
Input(p, tx) ==
  /\ pending' = [pending EXCEPT ![p] =
                   IF tx \in Range(@) THEN @ ELSE Append(@, tx)]
  /\ UNCHANGED <<iteration, timerFired, checkedProposal, view, sent>>

(***************************************************************************)
(* Runs                                                                    *)
(***************************************************************************)

\* The candidate chains of a nextIteration step of p, and the candidate
\* messages of a faulty step. In this module, they are all chains and all
\* messages, as in Lean. A model of TLC replaces them with finite sets that
\* give the same successor states.
NextIterationChains(p) == Chain
FaultyMessages(p) == Message

\* The next-state relation: a legal, enabled step. A step is legal when an
\* honest process takes it, or when a faulty process sends to an honest
\* process.
Next ==
  \/ \E p \in Honest : \E m \in view[p] : CheckProposal(p, m)
  \/ \E p \in Honest : FireTimer(p)
  \/ \E p \in Honest : \E c, c2 \in NextIterationChains(p) : NextIteration(p, c, c2)
  \/ \E p \in Honest : Deliver(p)
  \/ \E p \in Faulty, c \in Honest : \E m \in FaultyMessages(p) : FaultyStep(p, m, c)
  \/ \E p \in Honest, tx \in Tx : Input(p, tx)

Spec == Init /\ [][Next]_vars

(***************************************************************************)
(* Safety statements (design, Section 4.1). Each one is an invariant of    *)
(* Spec. In each statement, p and q are honest processes.                  *)
(***************************************************************************)

\* The honest view: the union of the views of the honest processes.
HonestView == UNION {view[p] : p \in Honest}

\* The vote messages of the honest view. A notarization in the honest view
\* needs a vote in it, because a quorum is not empty.
HonestVotes == {m \in HonestView : m.type = "vote"}

\* Lemma 1: a message with an honest sender in the honest view is in the
\* pool. The views hold the votes inside their messages, so this also holds
\* for the votes inside S of another message.
Lemma1NoForgery ==
  \A m \in HonestView : m.sender \in Honest => m \in sent

\* Lemma 2: let b # b2 be blocks of height h, with b # bot_h and
\* b2 # bot_h. Then the honest view does not have a notarization for b and
\* also a notarization for b2.
Lemma2NotarizedUnique ==
  \A m, m2 \in HonestVotes :
    LET h == m.h
        b == m.block
        b2 == m2.block
    IN (m2.h = h /\ b # b2 /\ b # Dummy(h) /\ b2 # Dummy(h)) =>
         ~(HasNotarization(HonestView, h, b) /\ HasNotarization(HonestView, h, b2))

\* Lemma 3: if the honest view has a finalization for h, it has no
\* notarization for bot_h.
Lemma3NoDummyNotarization ==
  \A h \in {m.h : m \in {m \in HonestView : m.type = "finalize"}} :
    HasFinalization(HonestView, h) => ~HasNotarization(HonestView, h, Dummy(h))

\* The sequence s is a prefix of the sequence t.
IsPrefix(s, t) == Len(s) <= Len(t) /\ SubSeq(t, 1, Len(s)) = s

\* Theorem 2: let LOG be an output of p, and let LOG2 be an output of q.
\* Then one of them is a prefix of the other.
Theorem2Consistency ==
  \A p, q \in Honest :
    \A log \in Outputs(view[p]), log2 \in Outputs(view[q]) :
      IsPrefix(log, log2) \/ IsPrefix(log2, log)

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
