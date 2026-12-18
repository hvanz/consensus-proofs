------------------------ MODULE SimplexAsyncLivenessChains ------------------------
(***************************************************************************)
(* This module has facts about quorums, blocks, notarized chains and       *)
(* sequences. The proofs of the liveness statements cite them (design,     *)
(* Section 5.2). Each fact holds in each state, and no invariant is        *)
(* needed, except for the typing of the pending transactions in            *)
(* NewBlockInBlock.                                                        *)
(***************************************************************************)
EXTENDS SimplexAsyncSafety

(***************************************************************************)
(* Quorums                                                                 *)
(***************************************************************************)

\* The honest processes are a quorum, because the faulty processes are
\* fewer than n/3. So a vote of each honest process is a notarization.
LEMMA HonestIsQuorum == IsQuorum(Honest)
<1>1. /\ IsFiniteSet(Processes)
      /\ Faulty \subseteq Processes
      /\ 3 * Cardinality(Faulty) < Cardinality(Processes)
  BY ConfigAssumption
<1>2. /\ IsFiniteSet(Honest)
      /\ Cardinality(Honest) \in Nat
      /\ Cardinality(Honest) + Cardinality(Faulty) = Cardinality(Processes)
  BY <1>1, QuorumHonestPart DEF Honest
<1>3. Cardinality(Processes) \in Nat /\ Cardinality(Faulty) \in Nat
  BY <1>1, FS_Subset, FS_CardinalityType
<1>4. 2 * Cardinality(Processes) <= 3 * Cardinality(Honest)
  BY <1>1, <1>2, <1>3, SMT
<1>5. Honest \subseteq Processes
  BY DEF Honest
<1>6. QED
  BY <1>4, <1>5 DEF IsQuorum

\* Each quorum has an honest process.
LEMMA QuorumHasHonest ==
  ASSUME NEW Q, IsQuorum(Q)
  PROVE  \E r \in Honest : r \in Q
<1>1. \E r \in Honest : r \in Q /\ r \in Q
  BY QuorumIntersection
<1>2. QED
  BY <1>1

\* The set of honest processes is not empty.
LEMMA HonestNonempty == Honest # {}
<1>1. \E r \in Honest : r \in Honest
  BY HonestIsQuorum, QuorumHasHonest
<1>2. QED
  BY <1>1

(***************************************************************************)
(* Blocks                                                                  *)
(***************************************************************************)

\* The dummy block of height h is a block.
LEMMA DummyInBlock ==
  ASSUME NEW h \in Nat
  PROVE  Dummy(h) \in Block
<1>1. 0 \in Nat
  OBVIOUS
<1>2. Dummy(h) \in BlocksOfDepth[0]
  BY <1>1, BlocksOfDepthDef
<1>3. QED
  BY <1>1, <1>2 DEF Block

\* The blocks of depth d are blocks of depth d + 1.
LEMMA BlocksOfDepthSucc ==
  \A d \in Nat : BlocksOfDepth[d] \subseteq BlocksOfDepth[d + 1]
<1> SUFFICES ASSUME NEW d \in Nat PROVE BlocksOfDepth[d] \subseteq BlocksOfDepth[d + 1]
  OBVIOUS
<1>1. d + 1 \in Nat /\ d + 1 # 0 /\ d + 1 - 1 = d
  OBVIOUS
<1>2. BlocksOfDepth[d + 1] = BlocksNext(BlocksOfDepth[d])
  BY <1>1, BlocksOfDepthDef
<1>3. QED
  BY <1>2 DEF BlocksNext

\* The blocks of depth d are blocks of depth e, if d <= e.
LEMMA BlocksOfDepthMono ==
  \A d \in Nat : \A e \in Nat : d <= e => BlocksOfDepth[d] \subseteq BlocksOfDepth[e]
<1> SUFFICES ASSUME NEW d \in Nat
             PROVE  \A e \in Nat : d <= e => BlocksOfDepth[d] \subseteq BlocksOfDepth[e]
  OBVIOUS
<1> DEFINE P(e) == d <= e => BlocksOfDepth[d] \subseteq BlocksOfDepth[e]
<1>1. P(0)
  <2>1. d <= 0 => d = 0
    BY SMT
  <2>2. QED
    BY <2>1 DEF P
<1>2. ASSUME NEW e \in Nat, P(e) PROVE P(e + 1)
  <2> SUFFICES ASSUME d <= e + 1 PROVE BlocksOfDepth[d] \subseteq BlocksOfDepth[e + 1]
    BY DEF P
  <2>1. d <= e \/ d = e + 1
    BY SMT
  <2>2. CASE d <= e
    <3>1. BlocksOfDepth[d] \subseteq BlocksOfDepth[e]
      BY <1>2, <2>2 DEF P
    <3>2. BlocksOfDepth[e] \subseteq BlocksOfDepth[e + 1]
      BY BlocksOfDepthSucc
    <3>3. QED
      BY <3>1, <3>2
  <2>3. CASE d = e + 1
    BY <2>3
  <2>4. QED
    BY <2>1, <2>2, <2>3
<1>3. \A e \in Nat : P(e)
  BY <1>1, <1>2, NatInduction DEF P
<1>4. QED
  BY <1>3 DEF P

\* Each sequence of blocks is a sequence of blocks of depth d, for some d.
LEMMA SeqBlockDepth ==
  \A c \in Seq(Block) : \E d \in Nat : c \in Seq(BlocksOfDepth[d])
<1> DEFINE P(c) == \E d \in Nat : c \in Seq(BlocksOfDepth[d])
<1>1. P(<< >>)
  <2>1. 0 \in Nat /\ << >> \in Seq(BlocksOfDepth[0])
    BY EmptySeq
  <2>2. QED
    BY <2>1 DEF P
<1>2. \A c \in Seq(Block), b \in Block : P(c) => P(Append(c, b))
  <2> SUFFICES ASSUME NEW c \in Seq(Block), NEW b \in Block, P(c) PROVE P(Append(c, b))
    OBVIOUS
  <2>1. PICK d1 \in Nat : c \in Seq(BlocksOfDepth[d1])
    BY DEF P
  <2>2. PICK d2 \in Nat : b \in BlocksOfDepth[d2]
    BY DEF Block
  <2>3. d1 + d2 \in Nat /\ d1 <= d1 + d2 /\ d2 <= d1 + d2
    BY SMT
  <2>4. /\ BlocksOfDepth[d1] \subseteq BlocksOfDepth[d1 + d2]
        /\ BlocksOfDepth[d2] \subseteq BlocksOfDepth[d1 + d2]
    BY <2>3, BlocksOfDepthMono
  <2>5. c \in Seq(BlocksOfDepth[d1 + d2])
    BY <2>1, <2>4, SeqMonotonic
  <2>6. b \in BlocksOfDepth[d1 + d2]
    BY <2>2, <2>4
  <2>7. Append(c, b) \in Seq(BlocksOfDepth[d1 + d2])
    BY <2>5, <2>6, AppendProperties
  <2>8. QED
    BY <2>3, <2>7 DEF P
\* The definition of P must stay hidden here. Otherwise the prover does not
\* match P with the parameter of the induction theorem.
<1> HIDE DEF P
<1>3. \A c \in Seq(Block) : P(c)
  BY <1>1, <1>2, SequencesInductionAppend
<1>4. QED
  BY <1>3 DEF P

\* A block with a height, a parent chain of blocks and a sequence of
\* transactions is a block.
LEMMA MakeBlockInBlock ==
  ASSUME NEW h \in Nat, NEW parent \in Seq(Block), NEW txs \in Seq(Tx)
  PROVE  MakeBlock(h, parent, txs) \in Block
<1>1. PICK d \in Nat : parent \in Seq(BlocksOfDepth[d])
  BY SeqBlockDepth
<1>2. d + 1 \in Nat /\ d + 1 # 0 /\ d + 1 - 1 = d
  OBVIOUS
<1>3. BlocksOfDepth[d + 1] = BlocksNext(BlocksOfDepth[d])
  BY <1>2, BlocksOfDepthDef
<1>4. MakeBlock(h, parent, txs) \in BlocksOfDepth[d + 1]
  BY <1>1, <1>3 DEF BlocksNext, MakeBlock
<1>5. QED
  BY <1>2, <1>4 DEF Block

\* The sequence SelectSeq(s, Test) is a sequence of transactions. The proof
\* assistant knows this fact.
LEMMA SelectSeqType ==
  ASSUME NEW s \in Seq(Tx), NEW Test(_)
  PROVE  SelectSeq(s, Test) \in Seq(Tx)
OBVIOUS

\* An element of s that passes the test is an element of SelectSeq(s, Test).
LEMMA SelectSeqRange ==
  ASSUME NEW s \in Seq(Tx), NEW Test(_), NEW x \in Range(s), Test(x)
  PROVE  x \in Range(SelectSeq(s, Test))
<1> DEFINE P(t) == x \in Range(t) => x \in Range(SelectSeq(t, Test))
<1>1. P(<< >>)
  <2>1. Len(<< >>) = 0 /\ << >> \in Seq(Tx)
    BY EmptySeq
  <2>2. Range(<< >>) = {}
    BY <2>1, RangeEquality
  <2>3. QED
    BY <2>2 DEF P
<1>2. \A t \in Seq(Tx), e \in Tx : P(t) => P(Append(t, e))
  <2> SUFFICES ASSUME NEW t \in Seq(Tx), NEW e \in Tx, P(t) PROVE P(Append(t, e))
    OBVIOUS
  <2>1. SelectSeq(t, Test) \in Seq(Tx)
    BY SelectSeqType
  <2>2. SelectSeq(Append(t, e), Test)
          = IF Test(e) THEN Append(SelectSeq(t, Test), e) ELSE SelectSeq(t, Test)
    OBVIOUS
  <2>3. Range(Append(t, e)) = Range(t) \cup {e}
    BY AppendProperties
  <2>4. Range(Append(SelectSeq(t, Test), e)) = Range(SelectSeq(t, Test)) \cup {e}
    BY <2>1, AppendProperties
  <2>5. ASSUME x \in Range(Append(t, e)) PROVE x \in Range(SelectSeq(Append(t, e), Test))
    <3>1. CASE x = e
      <4>1. SelectSeq(Append(t, e), Test) = Append(SelectSeq(t, Test), e)
        BY <2>2, <3>1
      <4>2. QED
        BY <3>1, <4>1, <2>4
    <3>2. CASE x \in Range(t)
      <4>1. x \in Range(SelectSeq(t, Test))
        BY <3>2 DEF P
      <4>2. QED
        BY <2>2, <2>4, <4>1
    <3>3. QED
      BY <2>3, <2>5, <3>1, <3>2
  <2>6. QED
    BY <2>5 DEF P
<1>3. \A t \in Seq(Tx) : P(t)
  BY <1>1, <1>2, SequencesInductionAppend
<1>4. QED
  BY <1>3 DEF P

\* The new block of a leader is a block, if its pending transactions have the
\* right type.
LEMMA NewBlockInBlock ==
  ASSUME NEW p \in Processes, NEW c2 \in Seq(Block),
         pending \in [Processes -> Seq(Tx)], iteration[p] \in Nat
  PROVE  NewBlock(p, c2) \in Block
<1>1. pending[p] \in Seq(Tx)
  OBVIOUS
<1>2. SelectSeq(pending[p], LAMBDA tx : tx \notin Range(Linearize(c2))) \in Seq(Tx)
  BY <1>1, SelectSeqType
<1>3. iteration[p] + 1 \in Nat
  OBVIOUS
<1>4. QED
  BY <1>2, <1>3, MakeBlockInBlock DEF NewBlock

(***************************************************************************)
(* Prefixes and extensions of chains                                       *)
(***************************************************************************)

\* The first i elements of the first k elements of a sequence are the first
\* i elements of the sequence, if i <= k.
LEMMA TakeOfTake ==
  ASSUME NEW S, NEW s \in Seq(S), NEW k \in 0..Len(s), NEW i \in 0..k
  PROVE  Take(Take(s, k), i) = Take(s, i)
<1>1. Len(s) \in Nat
  BY LenProperties
<1>2. /\ Take(s, k) \in Seq(S)
      /\ Len(Take(s, k)) = k
      /\ \A j \in 1..k : Take(s, k)[j] = s[j]
  BY <1>1, SubSeqPrefix DEF Take
<1>3. i \in 0..Len(s) /\ i \in 0..Len(Take(s, k))
  BY <1>1, <1>2, SMT
<1>4. /\ Take(Take(s, k), i) \in Seq(S)
      /\ Len(Take(Take(s, k), i)) = i
      /\ \A j \in 1..i : Take(Take(s, k), i)[j] = Take(s, k)[j]
  BY <1>2, <1>3, SubSeqPrefix DEF Take
<1>5. /\ Take(s, i) \in Seq(S)
      /\ Len(Take(s, i)) = i
      /\ \A j \in 1..i : Take(s, i)[j] = s[j]
  BY <1>1, <1>3, SubSeqPrefix DEF Take
<1>6. \A j \in 1..i : Take(Take(s, k), i)[j] = Take(s, i)[j]
  <2> SUFFICES ASSUME NEW j \in 1..i PROVE Take(Take(s, k), i)[j] = Take(s, i)[j]
    OBVIOUS
  <2>1. j \in 1..k
    BY <1>1, SMT
  <2>2. QED
    BY <1>2, <1>4, <1>5, <2>1
<1>7. QED
  BY <1>4, <1>5, <1>6, SeqEqual

\* Let d be a prefix of a sequence s. Then the first i elements of d are the
\* first i elements of s, if i <= Len(d).
LEMMA TakeOfPrefix ==
  ASSUME NEW S, NEW s \in Seq(S), NEW d \in Seq(S), IsPrefix(d, s), NEW i \in 0..Len(d)
  PROVE  Take(d, i) = Take(s, i)
<1>1. /\ Len(d) \in Nat
      /\ Len(s) \in Nat
      /\ Len(d) <= Len(s)
      /\ SubSeq(s, 1, Len(d)) = d
  BY LenProperties DEF IsPrefix
<1>2. Len(d) \in 0..Len(s)
  BY <1>1, SMT
<1>3. d = Take(s, Len(d))
  BY <1>1 DEF Take
<1>4. Take(Take(s, Len(d)), i) = Take(s, i)
  BY <1>2, TakeOfTake
<1>5. QED
  BY <1>3, <1>4

\* The first k elements of a sequence are a prefix of the sequence with the
\* length k.
LEMMA TakeIsPrefix ==
  ASSUME NEW S, NEW s \in Seq(S), NEW k \in 0..Len(s)
  PROVE  /\ Take(s, k) \in Seq(S)
         /\ Len(Take(s, k)) = k
         /\ \A j \in 1..k : Take(s, k)[j] = s[j]
         /\ IsPrefix(Take(s, k), s)
<1>1. Len(s) \in Nat
  BY LenProperties
<1>2. /\ Take(s, k) \in Seq(S)
      /\ Len(Take(s, k)) = k
      /\ \A j \in 1..k : Take(s, k)[j] = s[j]
  BY <1>1, SubSeqPrefix DEF Take
<1>3. k <= Len(s)
  BY <1>1, SMT
<1>4. IsPrefix(Take(s, k), s)
  BY <1>2, <1>3 DEF IsPrefix, Take
<1>5. QED
  BY <1>2, <1>4

\* A sequence is a prefix of the sequence with one more element at the end.
LEMMA PrefixAppend ==
  ASSUME NEW S, NEW s \in Seq(S), NEW e \in S
  PROVE  IsPrefix(s, Append(s, e))
<1>1. << e >> \in Seq(S)
  OBVIOUS
<1>2. Append(s, e) = s \o << e >>
  BY AppendIsConcat
<1>3. QED
  BY <1>1, <1>2, PrefixConcat

\* The first Len(s) elements of Append(s, e) are the sequence s.
LEMMA TakeOfAppend ==
  ASSUME NEW S, NEW s \in Seq(S), NEW e \in S
  PROVE  Take(Append(s, e), Len(s)) = s
<1>1. IsPrefix(s, Append(s, e))
  BY PrefixAppend
<1>2. SubSeq(Append(s, e), 1, Len(s)) = s
  BY <1>1 DEF IsPrefix
<1>3. QED
  BY <1>2 DEF Take

\* The value of LastD for Append(s, e) is e.
LEMMA LastDAppend ==
  ASSUME NEW S, NEW s \in Seq(S), NEW e \in S
  PROVE  LastD(Append(s, e)) = e
<1>1. /\ Append(s, e) # << >>
      /\ Len(Append(s, e)) = Len(s) + 1
      /\ Append(s, e)[Len(s) + 1] = e
  BY AppendProperties
<1>2. QED
  BY <1>1 DEF LastD

\* Let d be a prefix of a chain s. Let i be a position of d. A block fits at i
\* in d if and only if it fits at i in s.
LEMMA FitsAtPrefix ==
  ASSUME NEW s \in Seq(Block), NEW d \in Seq(Block), IsPrefix(d, s),
         NEW i \in 0..Len(d), NEW b \in Block
  PROVE  FitsAt(d, i, b) <=> FitsAt(s, i, b)
<1>1. Take(d, i) = Take(s, i)
  BY TakeOfPrefix
<1>2. BlockShape(b)
  BY BlockCases
<1>3. CASE b = Genesis
  BY <1>3 DEF FitsAt, Genesis
<1>4. CASE \E k \in Nat : b = Dummy(k)
  BY <1>4 DEF FitsAt, Dummy
<1>5. CASE \E k \in Nat : \E parent : \E txs \in Seq(Tx) : b = MakeBlock(k, parent, txs)
  BY <1>1, <1>5 DEF FitsAt, MakeBlock
<1>6. QED
  BY <1>2, <1>3, <1>4, <1>5 DEF BlockShape

\* Let c be a blockchain, and let a block b fit at the position Len(c) of
\* Append(c, b). Then Append(c, b) is a blockchain.
LEMMA BlockchainAppend ==
  ASSUME NEW c \in Seq(Block), NEW b \in Block,
         IsBlockchain(c), FitsAt(Append(c, b), Len(c), b)
  PROVE  /\ Append(c, b) \in Seq(Block)
         /\ Len(Append(c, b)) = Len(c) + 1
         /\ IsBlockchain(Append(c, b))
<1>1. /\ Len(c) \in Nat
      /\ Append(c, b) \in Seq(Block)
      /\ Len(Append(c, b)) = Len(c) + 1
      /\ Append(c, b) # << >>
      /\ \A i \in 1..Len(c) : Append(c, b)[i] = c[i]
      /\ Append(c, b)[Len(c) + 1] = b
  BY LenProperties, AppendProperties
<1>2. IsPrefix(c, Append(c, b))
  BY PrefixAppend
<1>3. \A i \in 0..(Len(Append(c, b)) - 1) : FitsAt(Append(c, b), i, At(Append(c, b), i))
  <2> SUFFICES ASSUME NEW i \in 0..(Len(Append(c, b)) - 1)
               PROVE  FitsAt(Append(c, b), i, At(Append(c, b), i))
    OBVIOUS
  <2>1. i \in 0..Len(c)
    BY <1>1, SMT
  <2>2. CASE i = Len(c)
    <3>1. At(Append(c, b), i) = b
      BY <1>1, <2>2 DEF At
    <3>2. QED
      BY <2>2, <3>1
  <2>3. CASE i # Len(c)
    <3>1. i \in 0..(Len(c) - 1) /\ i + 1 \in 1..Len(c)
      BY <1>1, <2>1, <2>3, SMT
    <3>2. At(Append(c, b), i) = At(c, i)
      BY <1>1, <3>1 DEF At
    <3>3. FitsAt(c, i, At(c, i))
      BY <3>1 DEF IsBlockchain
    <3>4. At(c, i) \in Block
      BY <3>1, ElementOfSeq DEF At
    <3>5. QED
      BY <1>2, <2>1, <3>2, <3>3, <3>4, FitsAtPrefix
  <2>4. QED
    BY <2>2, <2>3
<1>4. QED
  BY <1>1, <1>3 DEF IsBlockchain

\* Let b be the block MakeBlock(h, c, txs), where c is a blockchain of length
\* h and h is not 0. Then b is a block, and Append(c, b) is a blockchain.
LEMMA BlockchainAppendBlock ==
  ASSUME NEW c \in Seq(Block), NEW h \in Nat, NEW txs \in Seq(Tx), NEW b,
         IsBlockchain(c), Len(c) = h, h # 0, b = MakeBlock(h, c, txs)
  PROVE  /\ b \in Block
         /\ Append(c, b) \in Seq(Block)
         /\ Len(Append(c, b)) = h + 1
         /\ IsBlockchain(Append(c, b))
<1>1. b \in Block
  BY MakeBlockInBlock
<1>2. Take(Append(c, b), Len(c)) = c
  BY <1>1, TakeOfAppend
<1>3. FitsAt(Append(c, b), Len(c), b)
  BY <1>2 DEF FitsAt, MakeBlock
<1>4. QED
  BY <1>1, <1>3, BlockchainAppend

(***************************************************************************)
(* Notarizations and notarized chains                                      *)
(***************************************************************************)

\* A set of votes S that M holds gives a notarization in M for each
\* notarization in S.
LEMMA HasNotarizationInView ==
  ASSUME NEW M, NEW S, NEW h, NEW b,
         HasNotarizationIn(S, h, b), \A v \in S : VoteMsg(v) \in M
  PROVE  HasNotarization(M, h, b)
<1>1. PICK Q \in SUBSET Processes : IsQuorum(Q) /\ \A q \in Q : MkVote(q, h, b) \in S
  BY DEF HasNotarizationIn
<1>2. \A q \in Q : VoteMsg(MkVote(q, h, b)) \in M
  BY <1>1
<1>3. QED
  BY <1>1, <1>2 DEF HasNotarization

\* A notarization in M for the block at position i of c is a notarization in
\* the set VotesFor(M, c).
LEMMA NotarizationInVotesFor ==
  ASSUME NEW M, NEW c \in Seq(Block), NEW i \in Nat, NEW b,
         1 <= i, i < Len(c), At(c, i) = b, HasNotarization(M, i, b)
  PROVE  HasNotarizationIn(VotesFor(M, c), i, b)
<1>1. PICK Q \in SUBSET Processes : IsQuorum(Q) /\ \A q \in Q : VoteMsg(MkVote(q, i, b)) \in M
  BY DEF HasNotarization
<1>2. \A q \in Q : MkVote(q, i, b) \in VotesFor(M, c)
  <2> SUFFICES ASSUME NEW q \in Q PROVE MkVote(q, i, b) \in VotesFor(M, c)
    OBVIOUS
  <2>1. VoteMsg(MkVote(q, i, b)) \in M
    BY <1>1
  <2>2. /\ VoteMsg(MkVote(q, i, b)).type = "vote"
        /\ VoteMsg(MkVote(q, i, b)).h = i
        /\ VoteMsg(MkVote(q, i, b)).sender = q
        /\ VoteMsg(MkVote(q, i, b)).block = b
    BY DEF VoteMsg, MkVote
  <2>3. VoteMsg(MkVote(q, i, b)) \in {m \in M : /\ m.type = "vote"
                                                 /\ 1 <= m.h
                                                 /\ m.h < Len(c)
                                                 /\ At(c, m.h) = m.block}
    BY <2>1, <2>2
  <2>4. MkVote(VoteMsg(MkVote(q, i, b)).sender, VoteMsg(MkVote(q, i, b)).h,
               VoteMsg(MkVote(q, i, b)).block) = MkVote(q, i, b)
    BY <2>2
  <2>5. QED
    BY <2>3, <2>4 DEF VotesFor
<1>3. QED
  BY <1>1, <1>2 DEF HasNotarizationIn

\* A notarized chain in M is a notarized chain in each larger set N.
LEMMA NotarizedChainMono ==
  ASSUME NEW M, NEW N, NEW c, M \subseteq N, NotarizedChain(M, c)
  PROVE  NotarizedChain(N, c)
<1>1. IsBlockchain(c) /\ \A i \in 1..(Len(c) - 1) : HasNotarization(M, i, At(c, i))
  BY DEF NotarizedChain
<1>2. \A i \in 1..(Len(c) - 1) : HasNotarization(N, i, At(c, i))
  BY <1>1, HasNotarizationMono
<1>3. QED
  BY <1>1, <1>2 DEF NotarizedChain

\* A finalized chain in M is a finalized chain in each larger set N.
LEMMA FinalizedChainMono ==
  ASSUME NEW M, NEW N, NEW c, M \subseteq N, FinalizedChain(M, c)
  PROVE  FinalizedChain(N, c)
<1>1. CASE c = << Genesis >>
  BY <1>1 DEF FinalizedChain
<1>2. CASE NotarizedChain(M, c) /\ 2 <= Len(c) /\ HasFinalization(M, Len(c) - 1)
  <2>1. NotarizedChain(N, c)
    BY <1>2, NotarizedChainMono
  <2>2. HasFinalization(N, Len(c) - 1)
    BY <1>2, HasFinalizationMono
  <2>3. QED
    BY <1>2, <2>1, <2>2 DEF FinalizedChain
<1>3. QED
  BY <1>1, <1>2 DEF FinalizedChain

\* The first k blocks of a notarized chain are a notarized chain.
LEMMA NotarizedChainTake ==
  ASSUME NEW M, NEW c \in Seq(Block), NEW k \in Nat,
         NotarizedChain(M, c), 1 <= k, k <= Len(c)
  PROVE  /\ Take(c, k) \in Seq(Block)
         /\ Len(Take(c, k)) = k
         /\ NotarizedChain(M, Take(c, k))
<1>1. Len(c) \in Nat /\ k \in 0..Len(c)
  BY LenProperties
<1>2. /\ Take(c, k) \in Seq(Block)
      /\ Len(Take(c, k)) = k
      /\ \A j \in 1..k : Take(c, k)[j] = c[j]
      /\ IsPrefix(Take(c, k), c)
  BY <1>1, TakeIsPrefix
<1>3. IsBlockchain(c) /\ \A i \in 1..(Len(c) - 1) : HasNotarization(M, i, At(c, i))
  BY DEF NotarizedChain
<1>4. IsBlockchain(Take(c, k))
  <2>1. Take(c, k) # << >>
    BY <1>2, EmptySeq
  <2>2. \A i \in 0..(Len(Take(c, k)) - 1) : FitsAt(Take(c, k), i, At(Take(c, k), i))
    <3> SUFFICES ASSUME NEW i \in 0..(Len(Take(c, k)) - 1)
                 PROVE  FitsAt(Take(c, k), i, At(Take(c, k), i))
      OBVIOUS
    <3>1. /\ i \in 0..(Len(c) - 1)
          /\ i + 1 \in 1..k
          /\ i + 1 \in 1..Len(c)
          /\ i \in 0..Len(Take(c, k))
      BY <1>1, <1>2, SMT
    <3>2. At(Take(c, k), i) = At(c, i)
      BY <1>2, <3>1 DEF At
    <3>3. FitsAt(c, i, At(c, i))
      BY <1>3, <3>1 DEF IsBlockchain
    <3>4. At(c, i) \in Block
      BY <3>1, ElementOfSeq DEF At
    <3>5. QED
      BY <1>2, <3>1, <3>2, <3>3, <3>4, FitsAtPrefix
  <2>3. QED
    BY <2>1, <2>2 DEF IsBlockchain
<1>5. \A i \in 1..(Len(Take(c, k)) - 1) : HasNotarization(M, i, At(Take(c, k), i))
  <2> SUFFICES ASSUME NEW i \in 1..(Len(Take(c, k)) - 1)
               PROVE  HasNotarization(M, i, At(Take(c, k), i))
    OBVIOUS
  <2>1. i \in 1..(Len(c) - 1) /\ i + 1 \in 1..k
    BY <1>1, <1>2, SMT
  <2>2. At(Take(c, k), i) = At(c, i)
    BY <1>2, <2>1 DEF At
  <2>3. QED
    BY <1>3, <2>1, <2>2
<1>6. QED
  BY <1>2, <1>4, <1>5 DEF NotarizedChain

\* A notarized chain of length h, and a notarization for bot_h, give a
\* notarized chain of length h + 1.
LEMMA NotarizedChainAppendDummy ==
  ASSUME NEW M, NEW c \in Seq(Block), NEW h \in Nat,
         1 <= h, Len(c) = h, NotarizedChain(M, c), HasNotarization(M, h, Dummy(h))
  PROVE  /\ Append(c, Dummy(h)) \in Seq(Block)
         /\ Len(Append(c, Dummy(h))) = h + 1
         /\ NotarizedChain(M, Append(c, Dummy(h)))
<1>1. Dummy(h) \in Block
  BY DummyInBlock
<1>2. IsBlockchain(c) /\ \A i \in 1..(Len(c) - 1) : HasNotarization(M, i, At(c, i))
  BY DEF NotarizedChain
<1>3. Len(c) \in Nat /\ Len(c) # 0
  BY LenProperties, SMT
<1>4. FitsAt(Append(c, Dummy(h)), Len(c), Dummy(h))
  BY <1>3 DEF FitsAt, Dummy
<1>5. /\ Append(c, Dummy(h)) \in Seq(Block)
      /\ Len(Append(c, Dummy(h))) = Len(c) + 1
      /\ IsBlockchain(Append(c, Dummy(h)))
  BY <1>1, <1>2, <1>4, BlockchainAppend
<1>6. \A i \in 1..(Len(Append(c, Dummy(h))) - 1) :
        HasNotarization(M, i, At(Append(c, Dummy(h)), i))
  <2> SUFFICES ASSUME NEW i \in 1..(Len(Append(c, Dummy(h))) - 1)
               PROVE  HasNotarization(M, i, At(Append(c, Dummy(h)), i))
    OBVIOUS
  <2>1. /\ Append(c, Dummy(h))[Len(c) + 1] = Dummy(h)
        /\ \A j \in 1..Len(c) : Append(c, Dummy(h))[j] = c[j]
    BY <1>1, AppendProperties
  <2>2. i \in 1..h
    BY <1>5, SMT
  <2>3. CASE i = h
    <3>1. At(Append(c, Dummy(h)), i) = Dummy(h)
      BY <2>1, <2>3 DEF At
    <3>2. QED
      BY <2>3, <3>1
  <2>4. CASE i # h
    <3>1. i \in 1..(Len(c) - 1) /\ i + 1 \in 1..Len(c)
      BY <1>3, <2>2, <2>4, SMT
    <3>2. At(Append(c, Dummy(h)), i) = At(c, i)
      BY <2>1, <3>1 DEF At
    <3>3. QED
      BY <1>2, <3>1, <3>2
  <2>5. QED
    BY <2>3, <2>4
<1>7. QED
  BY <1>5, <1>6 DEF NotarizedChain

\* Let c be a blockchain with a notarization in S for each block b_1, ...,
\* b_h. Let M hold the votes of S. Then c is a notarized chain in M. This is
\* the shape of a forwarded chain.
LEMMA NotarizedChainOfVotes ==
  ASSUME NEW M, NEW c \in Seq(Block), NEW S,
         IsBlockchain(c), \A v \in S : VoteMsg(v) \in M,
         \A i \in 1..(Len(c) - 1) : HasNotarizationIn(S, i, At(c, i))
  PROVE  NotarizedChain(M, c)
<1>1. \A i \in 1..(Len(c) - 1) : HasNotarization(M, i, At(c, i))
  BY HasNotarizationInView
<1>2. QED
  BY <1>1 DEF NotarizedChain

\* Let a proposal for h pass the checks. Let M hold the votes of the set S of
\* the proposal. Let M have a notarization for the last block of the proposal.
\* Then the chain of the proposal is a notarized chain in M.
LEMMA NotarizedChainOfProposal ==
  ASSUME NEW M, NEW h \in Nat, NEW chain \in Seq(Block), NEW S,
         ProposalPasses(h, chain, S), \A v \in S : VoteMsg(v) \in M,
         HasNotarization(M, h, LastD(chain))
  PROVE  NotarizedChain(M, chain)
<1>1. IsBlockchain(chain) /\ Len(chain) = h + 1 /\ chain # << >>
  BY DEF ProposalPasses, IsBlockchain
<1>2. LastD(chain) = chain[h + 1]
  BY <1>1 DEF LastD
<1>3. \A i \in 1..(Len(chain) - 1) : HasNotarization(M, i, At(chain, i))
  <2> SUFFICES ASSUME NEW i \in 1..(Len(chain) - 1)
               PROVE  HasNotarization(M, i, At(chain, i))
    OBVIOUS
  <2>1. i \in 1..h
    BY <1>1, SMT
  <2>2. CASE i < h
    <3>1. HasNotarizationIn(S, i, At(chain, i))
      BY <2>2 DEF ProposalPasses
    <3>2. QED
      BY <3>1, HasNotarizationInView
  <2>3. CASE i = h
    <3>1. At(chain, i) = LastD(chain)
      BY <1>2, <2>3 DEF At
    <3>2. QED
      BY <2>3, <3>1
  <2>4. QED
    BY <2>1, <2>2, <2>3, SMT
<1>4. QED
  BY <1>1, <1>3 DEF NotarizedChain

\* The chain with the genesis block alone is a notarized chain in each set M.
LEMMA GenesisChainNotarized ==
  ASSUME NEW M
  PROVE  /\ << Genesis >> \in Seq(Block)
         /\ Len(<< Genesis >>) = 1
         /\ NotarizedChain(M, << Genesis >>)
<1>1. << >> \in Seq(Block) /\ Len(<< >>) = 0 /\ Genesis \in Block
  BY EmptySeq, GenesisInBlock
<1>2. << Genesis >> = Append(<< >>, Genesis)
  BY <1>1, AppendIsConcat, ConcatEmptySeq
<1>3. /\ Append(<< >>, Genesis) \in Seq(Block)
      /\ Append(<< >>, Genesis) # << >>
      /\ Len(Append(<< >>, Genesis)) = 1
      /\ Append(<< >>, Genesis)[1] = Genesis
  BY <1>1, AppendProperties
<1>4. /\ << Genesis >> \in Seq(Block)
      /\ << Genesis >> # << >>
      /\ Len(<< Genesis >>) = 1
      /\ << Genesis >>[1] = Genesis
  BY <1>2, <1>3
<1>5. FitsAt(<< Genesis >>, 0, At(<< Genesis >>, 0))
  BY <1>4 DEF At, FitsAt, Genesis
<1>6. IsBlockchain(<< Genesis >>)
  BY <1>4, <1>5 DEF IsBlockchain
<1>7. QED
  BY <1>4, <1>6 DEF NotarizedChain

\* Two blockchains of the same length h + 1 are equal, if they have the same
\* block at position h, and this block is not bot_h.
LEMMA ChainEqOfLast ==
  ASSUME NEW c \in Seq(Block), NEW c2 \in Seq(Block), NEW h \in Nat,
         IsBlockchain(c), IsBlockchain(c2), 1 <= h, Len(c) = h + 1, Len(c2) = h + 1,
         At(c, h) = At(c2, h), At(c, h) # Dummy(h)
  PROVE  c = c2
<1>1. Len(c) \in Nat /\ Len(c2) \in Nat /\ h < Len(c2)
  BY LenProperties, SMT
<1>2. IsPrefix(c, c2)
  BY <1>1, ChainPrefix
<1>3. SubSeq(c2, 1, Len(c)) = c
  BY <1>2 DEF IsPrefix
<1>4. SubSeq(c2, 1, Len(c2)) = c2
  BY SubSeqFull
<1>5. Len(c) = Len(c2)
  OBVIOUS
<1>6. QED
  BY <1>3, <1>4, <1>5

(***************************************************************************)
(* Proposals and outputs                                                   *)
(***************************************************************************)

\* The initial proposal passes the checks, and its chain is a chain.
LEMMA InitProposalFacts ==
  /\ InitProposal.type = "propose"
  /\ InitProposal.sender = Leader[1]
  /\ InitProposal.h = 1
  /\ InitProposal.chain \in Seq(Block)
  /\ ProposalPasses(1, InitProposal.chain, InitProposal.votes)
<1>1. /\ << Genesis >> \in Seq(Block)
      /\ Len(<< Genesis >>) = 1
      /\ NotarizedChain({}, << Genesis >>)
  BY GenesisChainNotarized
<1>2. IsBlockchain(<< Genesis >>)
  BY <1>1 DEF NotarizedChain
<1>3. << >> \in Seq(Tx)
  BY EmptySeq
<1>4. /\ MakeBlock(1, << Genesis >>, << >>) \in Block
      /\ Append(<< Genesis >>, MakeBlock(1, << Genesis >>, << >>)) \in Seq(Block)
      /\ Len(Append(<< Genesis >>, MakeBlock(1, << Genesis >>, << >>))) = 1 + 1
      /\ IsBlockchain(Append(<< Genesis >>, MakeBlock(1, << Genesis >>, << >>)))
  BY <1>1, <1>2, <1>3, BlockchainAppendBlock
<1>5. InitProposal.chain = Append(<< Genesis >>, MakeBlock(1, << Genesis >>, << >>))
  BY <1>1, <1>4 DEF InitProposal, Propose
<1>6. /\ InitProposal.type = "propose"
      /\ InitProposal.sender = Leader[1]
      /\ InitProposal.h = 1
      /\ InitProposal.votes = {}
  BY DEF InitProposal, Propose
<1>7. LastD(Append(<< Genesis >>, MakeBlock(1, << Genesis >>, << >>)))
        = MakeBlock(1, << Genesis >>, << >>)
  BY <1>1, <1>4, LastDAppend
<1>8. LastD(InitProposal.chain) # Dummy(1)
  BY <1>5, <1>7 DEF MakeBlock, Dummy
<1>9. ProposalPasses(1, InitProposal.chain, InitProposal.votes)
  BY <1>4, <1>5, <1>6, <1>8 DEF ProposalPasses
<1>10. QED
  BY <1>4, <1>5, <1>6, <1>9

\* Let b be a block with the transactions of pend that are not in the
\* linearization of c. Then each transaction of pend is in the linearization
\* of Append(c, b).
LEMMA PendingInLinearization ==
  ASSUME NEW c \in Seq(Block), NEW pend \in Seq(Tx), NEW b \in Block,
         BlockTxs(b) = SelectSeq(pend, LAMBDA tx : tx \notin Range(Linearize(c)))
  PROVE  \A tx \in Range(pend) : tx \in Range(Linearize(Append(c, b)))
<1>1. Linearize(Append(c, b)) = Linearize(c) \o BlockTxs(b)
  BY LinearizeAppend
<1>2. Linearize(c) \in Seq(Tx) /\ BlockTxs(b) \in Seq(Tx)
  BY LinearizeType, BlockTxsType
<1>3. Range(Linearize(c) \o BlockTxs(b)) = Range(Linearize(c)) \cup Range(BlockTxs(b))
  BY <1>2, RangeConcatenation
<1>4. ASSUME NEW y \in Range(pend) PROVE y \in Range(Linearize(Append(c, b)))
  <2>1. CASE y \in Range(Linearize(c))
    BY <1>1, <1>3, <2>1
  <2>2. CASE y \notin Range(Linearize(c))
    <3>1. y \in Range(SelectSeq(pend, LAMBDA tx : tx \notin Range(Linearize(c))))
      BY <2>2, SelectSeqRange
    <3>2. QED
      BY <1>1, <1>3, <3>1
  <2>3. QED
    BY <2>1, <2>2
<1>5. QED
  BY <1>4

\* Let p be a leader with a notarized chain c2 of height h, where h is the
\* iteration of p. The proposal of p is for h + 1. Its chain passes the
\* checks. Each pending transaction of p is in the linearization of this
\* chain.
LEMMA NewProposalFacts ==
  ASSUME NEW p \in Processes, NEW c2 \in Seq(Block),
         pending \in [Processes -> Seq(Tx)], iteration[p] \in Nat,
         NotarizedChain(view[p], c2), Len(c2) = iteration[p] + 1
  PROVE  /\ NewProposal(p, c2).type = "propose"
         /\ NewProposal(p, c2).sender = p
         /\ NewProposal(p, c2).h = iteration[p] + 1
         /\ NewProposal(p, c2).chain \in Seq(Block)
         /\ ProposalPasses(iteration[p] + 1, NewProposal(p, c2).chain, NewProposal(p, c2).votes)
         /\ \A tx \in Range(pending[p]) : tx \in Range(Linearize(NewProposal(p, c2).chain))
<1>1. IsBlockchain(c2) /\ \A i \in 1..(Len(c2) - 1) : HasNotarization(view[p], i, At(c2, i))
  BY DEF NotarizedChain
<1>2. iteration[p] + 1 \in Nat /\ iteration[p] + 1 # 0 /\ Len(c2) = iteration[p] + 1
  OBVIOUS
<1>3. NewBlock(p, c2) \in Block
  BY NewBlockInBlock
<1>4. NewBlock(p, c2) = MakeBlock(iteration[p] + 1, c2,
                                  SelectSeq(pending[p], LAMBDA tx : tx \notin Range(Linearize(c2))))
  BY DEF NewBlock
<1>5. SelectSeq(pending[p], LAMBDA tx : tx \notin Range(Linearize(c2))) \in Seq(Tx)
  BY SelectSeqType
<1>6. /\ NewBlock(p, c2) \in Block
      /\ Append(c2, NewBlock(p, c2)) \in Seq(Block)
      /\ Len(Append(c2, NewBlock(p, c2))) = iteration[p] + 1 + 1
      /\ IsBlockchain(Append(c2, NewBlock(p, c2)))
  BY <1>1, <1>2, <1>4, <1>5, BlockchainAppendBlock
<1>7. NewProposal(p, c2).chain = Append(c2, NewBlock(p, c2))
  BY <1>3, AppendIsConcat DEF NewProposal, Propose
<1>8. /\ NewProposal(p, c2).type = "propose"
      /\ NewProposal(p, c2).sender = p
      /\ NewProposal(p, c2).h = iteration[p] + 1
      /\ NewProposal(p, c2).votes = VotesFor(view[p], c2)
  BY DEF NewProposal, Propose
<1>9. LastD(Append(c2, NewBlock(p, c2))) # Dummy(iteration[p] + 1)
  <2>1. LastD(Append(c2, NewBlock(p, c2))) = NewBlock(p, c2)
    BY <1>3, LastDAppend
  <2>2. NewBlock(p, c2).kind = "block"
    BY <1>4 DEF MakeBlock
  <2>3. QED
    BY <2>1, <2>2 DEF Dummy
<1>10. \A i \in 1..(Len(Append(c2, NewBlock(p, c2))) - 1) :
         i < iteration[p] + 1 =>
           HasNotarizationIn(VotesFor(view[p], c2), i, At(Append(c2, NewBlock(p, c2)), i))
  <2> SUFFICES ASSUME NEW i \in 1..(Len(Append(c2, NewBlock(p, c2))) - 1), i < iteration[p] + 1
               PROVE  HasNotarizationIn(VotesFor(view[p], c2), i,
                                        At(Append(c2, NewBlock(p, c2)), i))
    OBVIOUS
  <2>1. /\ i \in 1..(Len(c2) - 1)
        /\ i + 1 \in 1..Len(c2)
        /\ i \in Nat
        /\ 1 <= i
        /\ i < Len(c2)
    BY <1>2, SMT
  <2>2. At(Append(c2, NewBlock(p, c2)), i) = At(c2, i)
    BY <1>3, <2>1, AppendProperties DEF At
  <2>3. HasNotarization(view[p], i, At(c2, i))
    BY <1>1, <2>1
  <2>4. QED
    BY <2>1, <2>2, <2>3, NotarizationInVotesFor
<1>11. ProposalPasses(iteration[p] + 1, Append(c2, NewBlock(p, c2)), VotesFor(view[p], c2))
  BY <1>2, <1>6, <1>9, <1>10 DEF ProposalPasses
<1>12. BlockTxs(NewBlock(p, c2))
         = SelectSeq(pending[p], LAMBDA tx : tx \notin Range(Linearize(c2)))
  BY <1>4 DEF BlockTxs, MakeBlock
<1>13. \A tx \in Range(pending[p]) : tx \in Range(Linearize(Append(c2, NewBlock(p, c2))))
  <2>1. pending[p] \in Seq(Tx)
    OBVIOUS
  <2>2. QED
    BY <1>3, <1>12, <2>1, PendingInLinearization
<1>14. QED
  BY <1>6, <1>7, <1>8, <1>11, <1>13

\* The linearization of a finalized chain is an output.
LEMMA OutputOfFinalized ==
  ASSUME NEW M, NEW c \in Seq(Block), FinalizedChain(M, c)
  PROVE  Linearize(c) \in Outputs(M)
<1>1. c \in Chain
  BY DEF Chain
<1>2. QED
  BY <1>1 DEF Outputs

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
