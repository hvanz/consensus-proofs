-------------------------- MODULE SimplexAsyncSafety --------------------------
(***************************************************************************)
(* The safety statements of the Async level: Lemmas 2 and 3 and Theorem 2  *)
(* (design, Sections 4.1 and 5.1; Lean files Safety/Notarization.lean and  *)
(* Safety/Consistency.lean). Each one is an invariant of Spec.             *)
(*                                                                         *)
(* The proofs follow the Lean proofs and the proofs of the paper. Two      *)
(* quorums have an honest process in common (SimplexAsyncQuorum). By       *)
(* Lemma 1, this process sent its two messages (PoolInv). By the vote      *)
(* facts, it does not send both (VoteInv). Theorem 2 uses the facts about  *)
(* the blockchains of SimplexAsyncChains.                                  *)
(***************************************************************************)
EXTENDS SimplexAsyncVotes, SimplexAsyncQuorum, SimplexAsyncChains

(***************************************************************************)
(* The honest view                                                         *)
(***************************************************************************)

\* The view of an honest process is a part of the honest view.
LEMMA ViewSubsetHonestView ==
  ASSUME NEW p \in Honest
  PROVE  view[p] \subseteq HonestView
BY DEF HonestView

\* A notarization or a finalization in a smaller set of messages is a
\* notarization or a finalization in a larger set.
LEMMA HasNotarizationMono ==
  ASSUME NEW M, NEW N, NEW h, NEW b, M \subseteq N, HasNotarization(M, h, b)
  PROVE  HasNotarization(N, h, b)
BY DEF HasNotarization

LEMMA HasFinalizationMono ==
  ASSUME NEW M, NEW N, NEW h, M \subseteq N, HasFinalization(M, h)
  PROVE  HasFinalization(N, h)
BY DEF HasFinalization

\* Lemma 1 is part 4 of PoolInv.
LEMMA PoolInvImpliesLemma1 == PoolInv => Lemma1NoForgery
BY DEF PoolInv, PoolInvAt, Lemma1NoForgery, HonestView

\* By Lemma 1, a vote message or a finalize message of an honest process in
\* the honest view is in the pool.
LEMMA HonestVoteInPool ==
  ASSUME NEW r \in Honest, NEW h, NEW b, Lemma1NoForgery,
         VoteMsg(MkVote(r, h, b)) \in HonestView
  PROVE  VoteMsg(MkVote(r, h, b)) \in sent
<1>1. VoteMsg(MkVote(r, h, b)).sender = r
  BY DEF VoteMsg, MkVote
<1>2. QED
  BY <1>1 DEF Lemma1NoForgery

LEMMA HonestFinalizeInPool ==
  ASSUME NEW r \in Honest, NEW h, Lemma1NoForgery,
         Finalize(r, h) \in HonestView
  PROVE  Finalize(r, h) \in sent
<1>1. Finalize(r, h).sender = r
  BY DEF Finalize
<1>2. QED
  BY <1>1 DEF Lemma1NoForgery

(***************************************************************************)
(* Lemmas 2 and 3                                                          *)
(***************************************************************************)

\* Lemma 2 for any height h and any blocks b and b2: let b # b2, and let
\* neither be bot_h. The honest view does not have a notarization for b and
\* also a notarization for b2.
LEMMA Lemma2General ==
  ASSUME NEW h, NEW b, NEW b2, Lemma1NoForgery, VoteInv4,
         b # b2, b # Dummy(h), b2 # Dummy(h)
  PROVE  ~(HasNotarization(HonestView, h, b) /\ HasNotarization(HonestView, h, b2))
<1> SUFFICES ASSUME HasNotarization(HonestView, h, b), HasNotarization(HonestView, h, b2)
             PROVE  FALSE
  OBVIOUS
<1>1. PICK Q \in SUBSET Processes :
        IsQuorum(Q) /\ \A q \in Q : VoteMsg(MkVote(q, h, b)) \in HonestView
  BY DEF HasNotarization
<1>2. PICK Q2 \in SUBSET Processes :
        IsQuorum(Q2) /\ \A q \in Q2 : VoteMsg(MkVote(q, h, b2)) \in HonestView
  BY DEF HasNotarization
<1>3. PICK r \in Honest : r \in Q /\ r \in Q2
  BY <1>1, <1>2, QuorumIntersection
<1>4. VoteMsg(MkVote(r, h, b)) \in sent
  BY <1>1, <1>3, HonestVoteInPool
<1>5. VoteMsg(MkVote(r, h, b2)) \in sent
  BY <1>2, <1>3, HonestVoteInPool
<1>6. r \in Processes
  BY DEF Honest
<1>7. QED
  BY <1>4, <1>5, <1>6 DEF VoteInv4

\* Lemma 3 for any height h: if the honest view has a finalization for h, it
\* has no notarization for bot_h.
LEMMA Lemma3General ==
  ASSUME NEW h, Lemma1NoForgery, VoteInv5, HasFinalization(HonestView, h)
  PROVE  ~HasNotarization(HonestView, h, Dummy(h))
<1> SUFFICES ASSUME HasNotarization(HonestView, h, Dummy(h))
             PROVE  FALSE
  OBVIOUS
<1>1. PICK Q \in SUBSET Processes :
        IsQuorum(Q) /\ \A q \in Q : Finalize(q, h) \in HonestView
  BY DEF HasFinalization
<1>2. PICK Q2 \in SUBSET Processes :
        IsQuorum(Q2) /\ \A q \in Q2 : VoteMsg(MkVote(q, h, Dummy(h))) \in HonestView
  BY DEF HasNotarization
<1>3. PICK r \in Honest : r \in Q /\ r \in Q2
  BY <1>1, <1>2, QuorumIntersection
<1>4. Finalize(r, h) \in sent
  BY <1>1, <1>3, HonestFinalizeInPool
<1>5. VoteMsg(MkVote(r, h, Dummy(h))) \in sent
  BY <1>2, <1>3, HonestVoteInPool
<1>6. r \in Processes
  BY DEF Honest
<1>7. QED
  BY <1>4, <1>5, <1>6 DEF VoteInv5

\* These two lemmas give the statements Lemma2NotarizedUnique and
\* Lemma3NoDummyNotarization from the general lemmas.
LEMMA Lemma2Statement ==
  ASSUME Lemma1NoForgery, VoteInv4
  PROVE  Lemma2NotarizedUnique
<1> SUFFICES ASSUME NEW m \in HonestVotes, NEW m2 \in HonestVotes,
                    m2.h = m.h, m.block # m2.block,
                    m.block # Dummy(m.h), m2.block # Dummy(m.h)
             PROVE  ~(HasNotarization(HonestView, m.h, m.block)
                      /\ HasNotarization(HonestView, m.h, m2.block))
  BY DEF Lemma2NotarizedUnique
<1>1. QED
  BY Lemma2General

LEMMA Lemma3Statement ==
  ASSUME Lemma1NoForgery, VoteInv5
  PROVE  Lemma3NoDummyNotarization
BY Lemma3General DEF Lemma3NoDummyNotarization

THEOREM Lemma2Inv == Spec => []Lemma2NotarizedUnique
<1>1. PoolInv /\ VoteInv => Lemma2NotarizedUnique
  BY PoolInvImpliesLemma1, Lemma2Statement DEF VoteInv
<1>2. QED
  BY <1>1, PoolInvariant, VoteInvariant, PTL

THEOREM Lemma3Inv == Spec => []Lemma3NoDummyNotarization
<1>1. PoolInv /\ VoteInv => Lemma3NoDummyNotarization
  BY PoolInvImpliesLemma1, Lemma3Statement DEF VoteInv
<1>2. QED
  BY <1>1, PoolInvariant, VoteInvariant, PTL

(***************************************************************************)
(* Theorem 2                                                               *)
(***************************************************************************)

\* Let c be a finalized blockchain of height h >= 1 in the view of the honest
\* process p, and let c2 be a notarized blockchain of height h or more in the
\* view of the honest process q. Then c is a prefix of c2.
LEMMA FinalizedPrefix ==
  ASSUME NEW p \in Honest, NEW q \in Honest, NEW c \in Seq(Block), NEW c2 \in Seq(Block),
         Lemma1NoForgery, VoteInv4, VoteInv5,
         NotarizedChain(view[p], c), 2 <= Len(c), HasFinalization(view[p], Len(c) - 1),
         NotarizedChain(view[q], c2), Len(c) <= Len(c2)
  PROVE  IsPrefix(c, c2)
<1>1. Len(c) \in Nat /\ Len(c2) \in Nat
  BY LenProperties
<1>2. PICK h : h = Len(c) - 1
  OBVIOUS
<1>3. h \in Nat /\ 1 <= h /\ Len(c) = h + 1 /\ h < Len(c2)
  BY <1>1, <1>2, SMT
<1>4. h \in 1..(Len(c) - 1) /\ h \in 1..(Len(c2) - 1)
  BY <1>1, <1>2, <1>3, SMT
\* Both blocks at the height h have a notarization in the honest view.
<1>5. HasNotarization(view[p], h, At(c, h)) /\ HasNotarization(view[q], h, At(c2, h))
  BY <1>4 DEF NotarizedChain
<1>6. HasNotarization(HonestView, h, At(c, h)) /\ HasNotarization(HonestView, h, At(c2, h))
  BY <1>5, ViewSubsetHonestView, HasNotarizationMono
<1>7. HasFinalization(HonestView, h)
  BY <1>2, ViewSubsetHonestView, HasFinalizationMono
\* Lemma 3: neither block is the dummy block.
<1>8. ~HasNotarization(HonestView, h, Dummy(h))
  BY <1>7, Lemma3General
<1>9. At(c, h) # Dummy(h) /\ At(c2, h) # Dummy(h)
  BY <1>6, <1>8
\* Lemma 2: the two blocks are equal.
<1>10. At(c, h) = At(c2, h)
  <2> SUFFICES ASSUME At(c, h) # At(c2, h) PROVE FALSE
    OBVIOUS
  <2>1. ~(HasNotarization(HonestView, h, At(c, h)) /\ HasNotarization(HonestView, h, At(c2, h)))
    BY <1>9, Lemma2General
  <2>2. QED
    BY <1>6, <2>1
<1>11. IsBlockchain(c) /\ IsBlockchain(c2)
  BY DEF NotarizedChain
<1>12. QED
  BY <1>3, <1>9, <1>10, <1>11, ChainPrefix

\* Theorem 2: let LOG be an output of the honest process p, and let LOG2 be
\* an output of the honest process q. Then LOG is a prefix of LOG2, or LOG2 is
\* a prefix of LOG.
LEMMA Theorem2Statement ==
  ASSUME Lemma1NoForgery, VoteInv4, VoteInv5
  PROVE  Theorem2Consistency
<1> SUFFICES ASSUME NEW p \in Honest, NEW q \in Honest,
                    NEW log \in Outputs(view[p]), NEW log2 \in Outputs(view[q])
             PROVE  IsPrefix(log, log2) \/ IsPrefix(log2, log)
  BY DEF Theorem2Consistency
<1>1. PICK c \in Chain : FinalizedChain(view[p], c) /\ log = Linearize(c)
  BY DEF Outputs
<1>2. PICK c2 \in Chain : FinalizedChain(view[q], c2) /\ log2 = Linearize(c2)
  BY DEF Outputs
<1>3. c \in Seq(Block) /\ c2 \in Seq(Block)
  BY DEF Chain
<1>4. log \in Seq(Tx) /\ log2 \in Seq(Tx)
  BY <1>1, <1>2, <1>3, LinearizeType
<1>5. CASE c = << Genesis >>
  BY <1>1, <1>4, <1>5, LinearizeGenesis, PrefixEmpty
<1>6. CASE c2 = << Genesis >>
  BY <1>2, <1>4, <1>6, LinearizeGenesis, PrefixEmpty
<1>7. CASE c # << Genesis >> /\ c2 # << Genesis >>
  <2>1. NotarizedChain(view[p], c) /\ 2 <= Len(c) /\ HasFinalization(view[p], Len(c) - 1)
    BY <1>1, <1>7 DEF FinalizedChain
  <2>2. NotarizedChain(view[q], c2) /\ 2 <= Len(c2) /\ HasFinalization(view[q], Len(c2) - 1)
    BY <1>2, <1>7 DEF FinalizedChain
  <2>3. Len(c) \in Nat /\ Len(c2) \in Nat
    BY <1>3, LenProperties
  <2>4. CASE Len(c) <= Len(c2)
    <3>1. IsPrefix(c, c2)
      BY <1>3, <2>1, <2>2, <2>4, FinalizedPrefix
    <3>2. QED
      BY <1>1, <1>2, <1>3, <3>1, LinearizePrefix
  <2>5. CASE Len(c2) <= Len(c)
    <3>1. IsPrefix(c2, c)
      BY <1>3, <2>1, <2>2, <2>5, FinalizedPrefix
    <3>2. QED
      BY <1>1, <1>2, <1>3, <3>1, LinearizePrefix
  <2>6. QED
    BY <2>3, <2>4, <2>5, SMT
<1>8. QED
  BY <1>5, <1>6, <1>7

THEOREM Theorem2Inv == Spec => []Theorem2Consistency
<1>1. PoolInv /\ VoteInv => Theorem2Consistency
  BY PoolInvImpliesLemma1, Theorem2Statement DEF VoteInv
<1>2. QED
  BY <1>1, PoolInvariant, VoteInvariant, PTL

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
