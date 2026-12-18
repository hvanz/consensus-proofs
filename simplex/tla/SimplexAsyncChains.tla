-------------------------- MODULE SimplexAsyncChains --------------------------
(***************************************************************************)
(* Facts about the blockchains and about Linearize (design, Section 5.1;   *)
(* Lean file Safety/Consistency.lean).                                     *)
(*                                                                         *)
(* 1. Two blockchains have the same block at a position h >= 1, and this   *)
(*    block is not bot_h. Then they have the same blocks before h,         *)
(*    because the block holds its parent chain (chain_take_eq).            *)
(* 2. If the first chain has the length h + 1, it is a prefix of the       *)
(*    other chain (chain_prefix).                                          *)
(* 3. If a chain is a prefix of another chain, the linearization of the    *)
(*    first chain is a prefix of the linearization of the other chain      *)
(*    (linearize_prefix).                                                  *)
(***************************************************************************)
EXTENDS SimplexAsyncBlocks, SequenceTheorems, TLAPS

(***************************************************************************)
(* Prefixes of sequences                                                   *)
(***************************************************************************)

\* The sequence SubSeq(s, 1, n) has the length n, and its elements are the
\* first n elements of s.
LEMMA SubSeqPrefix ==
  ASSUME NEW S, NEW s \in Seq(S), NEW n \in 0..Len(s)
  PROVE  /\ SubSeq(s, 1, n) \in Seq(S)
         /\ Len(SubSeq(s, 1, n)) = n
         /\ \A j \in 1..n : SubSeq(s, 1, n)[j] = s[j]
<1>1. Len(s) \in Nat /\ n \in Nat
  BY LenProperties
<1>2. \A i \in 1..n : s[i] \in S
  BY <1>1, ElementOfSeq
<1>3. /\ SubSeq(s, 1, n) \in Seq(S)
      /\ Len(SubSeq(s, 1, n)) = IF 1 <= n THEN n - 1 + 1 ELSE 0
      /\ \A j \in 1..(n - 1 + 1) : SubSeq(s, 1, n)[j] = s[1 + j - 1]
  BY <1>1, <1>2, SubSeqProperties
<1>4. Len(SubSeq(s, 1, n)) = n
  BY <1>1, <1>3, SMT
<1>5. \A j \in 1..n : SubSeq(s, 1, n)[j] = s[j]
  <2> SUFFICES ASSUME NEW j \in 1..n PROVE SubSeq(s, 1, n)[j] = s[j]
    OBVIOUS
  <2>1. j \in 1..(n - 1 + 1) /\ 1 + j - 1 = j
    BY <1>1, SMT
  <2>2. QED
    BY <1>3, <2>1
<1>6. QED
  BY <1>3, <1>4, <1>5

\* The first Len(s) elements of s make the sequence s.
LEMMA SubSeqFull ==
  ASSUME NEW S, NEW s \in Seq(S)
  PROVE  SubSeq(s, 1, Len(s)) = s
<1>1. Len(s) \in 0..Len(s)
  BY LenProperties
<1>2. /\ SubSeq(s, 1, Len(s)) \in Seq(S)
      /\ Len(SubSeq(s, 1, Len(s))) = Len(s)
      /\ \A j \in 1..Len(s) : SubSeq(s, 1, Len(s))[j] = s[j]
  BY <1>1, SubSeqPrefix
<1>3. QED
  BY <1>2, SeqEqual

\* The sequence s is a prefix of the sequence t if and only if s is not
\* longer than t and has the same element as t at each position of s.
LEMMA PrefixPointwise ==
  ASSUME NEW S, NEW s \in Seq(S), NEW t \in Seq(S)
  PROVE  IsPrefix(s, t) <=> (Len(s) <= Len(t) /\ \A i \in 1..Len(s) : s[i] = t[i])
<1>1. Len(s) \in Nat /\ Len(t) \in Nat
  BY LenProperties
<1>2. ASSUME IsPrefix(s, t)
      PROVE  \A i \in 1..Len(s) : s[i] = t[i]
  <2>1. Len(s) <= Len(t) /\ SubSeq(t, 1, Len(s)) = s
    BY <1>2 DEF IsPrefix
  <2>2. Len(s) \in 0..Len(t)
    BY <1>1, <2>1
  <2>3. QED
    BY <2>1, <2>2, SubSeqPrefix
<1>3. ASSUME Len(s) <= Len(t), \A i \in 1..Len(s) : s[i] = t[i]
      PROVE  IsPrefix(s, t)
  <2>1. Len(s) \in 0..Len(t)
    BY <1>1, <1>3
  <2>2. /\ SubSeq(t, 1, Len(s)) \in Seq(S)
        /\ Len(SubSeq(t, 1, Len(s))) = Len(s)
        /\ \A j \in 1..Len(s) : SubSeq(t, 1, Len(s))[j] = t[j]
    BY <2>1, SubSeqPrefix
  <2>3. SubSeq(t, 1, Len(s)) = s
    BY <1>3, <2>2, SeqEqual
  <2>4. QED
    BY <1>3, <2>3 DEF IsPrefix
<1>4. IsPrefix(s, t) => Len(s) <= Len(t)
  BY DEF IsPrefix
<1>5. QED
  BY <1>2, <1>3, <1>4

\* A sequence is a prefix of its concatenation with another sequence.
LEMMA PrefixConcat ==
  ASSUME NEW S, NEW s \in Seq(S), NEW t \in Seq(S)
  PROVE  IsPrefix(s, s \o t)
<1>1. s \o t \in Seq(S) /\ Len(s \o t) = Len(s) + Len(t)
  BY ConcatProperties
<1>2. Len(s) \in Nat /\ Len(t) \in Nat
  BY LenProperties
<1>3. Len(s) <= Len(s \o t)
  BY <1>1, <1>2, SMT
<1>4. \A i \in 1..Len(s) : (s \o t)[i] = s[i]
  <2> SUFFICES ASSUME NEW i \in 1..Len(s) PROVE (s \o t)[i] = s[i]
    OBVIOUS
  <2>1. i \in 1..(Len(s) + Len(t))
    BY <1>2, SMT
  <2>2. QED
    BY <2>1, ConcatProperties
<1>5. QED
  BY <1>1, <1>3, <1>4, PrefixPointwise

\* The empty sequence is a prefix of each sequence.
LEMMA PrefixEmpty ==
  ASSUME NEW S, NEW s \in Seq(S)
  PROVE  IsPrefix(<< >>, s)
<1>1. << >> \in Seq(S) /\ Len(<< >>) = 0
  BY EmptySeq
<1>2. Len(s) \in Nat
  BY LenProperties
<1>3. Len(<< >>) <= Len(s) /\ \A i \in 1..Len(<< >>) : (<< >>)[i] = s[i]
  BY <1>1, <1>2
<1>4. QED
  BY <1>1, <1>3, PrefixPointwise

(***************************************************************************)
(* Blockchains                                                             *)
(***************************************************************************)

\* Let two blockchains have the same block at a position h >= 1, and let this
\* block be not bot_h. Then the two blockchains have the same blocks before
\* h. The block holds its parent chain.
LEMMA ChainTakeEq ==
  ASSUME NEW c \in Seq(Block), NEW c2 \in Seq(Block), IsBlockchain(c), IsBlockchain(c2),
         NEW h \in Nat, 1 <= h, h < Len(c), h < Len(c2),
         At(c, h) = At(c2, h), At(c, h) # Dummy(h)
  PROVE  Take(c, h) = Take(c2, h)
<1>1. Len(c) \in Nat /\ Len(c2) \in Nat
  BY LenProperties
<1>2. h \in 0..(Len(c) - 1) /\ h \in 0..(Len(c2) - 1)
  BY <1>1, SMT
<1>3. FitsAt(c, h, At(c, h)) /\ FitsAt(c2, h, At(c2, h))
  BY <1>2 DEF IsBlockchain
<1>4. h + 1 \in 1..Len(c) /\ At(c, h) \in Block
  BY <1>1, ElementOfSeq, SMT DEF At
<1>5. BlockShape(At(c, h))
  BY <1>4, BlockCases
<1>6. CASE At(c, h) = Genesis
  BY <1>3, <1>6 DEF FitsAt, Genesis
<1>7. CASE \E k \in Nat : At(c, h) = Dummy(k)
  <2>1. PICK k \in Nat : At(c, h) = Dummy(k)
    BY <1>7
  <2>2. Dummy(k).h = h
    BY <1>3, <2>1 DEF FitsAt, Dummy
  <2>3. QED
    BY <2>1, <2>2 DEF Dummy
<1>8. CASE \E k \in Nat : \E parent : \E txs \in Seq(Tx) : At(c, h) = MakeBlock(k, parent, txs)
  <2>1. PICK k, parent, txs : At(c, h) = MakeBlock(k, parent, txs)
    BY <1>8
  <2>2. At(c2, h) = MakeBlock(k, parent, txs)
    BY <2>1
  <2>3. parent = Take(c, h) /\ parent = Take(c2, h)
    BY <1>3, <2>1, <2>2 DEF FitsAt, MakeBlock
  <2>4. QED
    BY <2>3
<1>9. QED
  BY <1>5, <1>6, <1>7, <1>8 DEF BlockShape

\* Let two blockchains have the same block at a position h >= 1, let this
\* block be not bot_h, and let the first blockchain have the length h + 1. If
\* the second blockchain is not shorter, the first one is a prefix of the
\* second one.
LEMMA ChainPrefix ==
  ASSUME NEW c \in Seq(Block), NEW c2 \in Seq(Block), IsBlockchain(c), IsBlockchain(c2),
         NEW h \in Nat, 1 <= h, Len(c) = h + 1, h < Len(c2),
         At(c, h) = At(c2, h), At(c, h) # Dummy(h)
  PROVE  IsPrefix(c, c2)
<1>1. Len(c) \in Nat /\ Len(c2) \in Nat /\ h < Len(c)
  BY LenProperties, SMT
<1>2. Take(c, h) = Take(c2, h)
  BY <1>1, ChainTakeEq
<1>3. h \in 0..Len(c) /\ h \in 0..Len(c2)
  BY <1>1, SMT
<1>4. \A j \in 1..h : c[j] = c2[j]
  <2> SUFFICES ASSUME NEW j \in 1..h PROVE c[j] = c2[j]
    OBVIOUS
  <2>1. SubSeq(c, 1, h)[j] = c[j] /\ SubSeq(c2, 1, h)[j] = c2[j]
    BY <1>3, SubSeqPrefix
  <2>2. QED
    BY <1>2, <2>1 DEF Take
<1>5. c[h + 1] = c2[h + 1]
  BY DEF At
<1>6. \A j \in 1..Len(c) : c[j] = c2[j]
  <2> SUFFICES ASSUME NEW j \in 1..Len(c) PROVE c[j] = c2[j]
    OBVIOUS
  <2>1. j \in 1..h \/ j = h + 1
    BY <1>1, SMT
  <2>2. QED
    BY <1>4, <1>5, <2>1
<1>7. Len(c) <= Len(c2)
  BY <1>1, SMT
<1>8. QED
  BY <1>6, <1>7, PrefixPointwise

(***************************************************************************)
(* The linearization                                                       *)
(***************************************************************************)

\* The transactions of a block form a sequence of transactions.
LEMMA BlockTxsType ==
  ASSUME NEW b \in Block
  PROVE  BlockTxs(b) \in Seq(Tx)
<1>1. BlockShape(b)
  BY BlockCases
<1>2. << >> \in Seq(Tx)
  BY EmptySeq
<1>3. CASE b = Genesis
  BY <1>2, <1>3 DEF Genesis, BlockTxs
<1>4. CASE \E h \in Nat : b = Dummy(h)
  BY <1>2, <1>4 DEF Dummy, BlockTxs
<1>5. CASE \E h \in Nat : \E parent : \E txs \in Seq(Tx) : b = MakeBlock(h, parent, txs)
  BY <1>5 DEF MakeBlock, BlockTxs
<1>6. QED
  BY <1>1, <1>3, <1>4, <1>5 DEF BlockShape

\* The linearization of the empty chain is the empty sequence.
LEMMA LinearizeEmpty == Linearize(<< >>) = << >>
<1>1. << >> \in Seq(Block) /\ Len(<< >>) = 0
  BY EmptySeq
<1>2. PICK f : /\ f = [i \in 0..Len(<< >>) |->
                         IF i = 0 THEN << >> ELSE f[i - 1] \o BlockTxs((<< >>)[i])]
                /\ Linearize(<< >>) = f[Len(<< >>)]
  BY <1>1, LinearizeUnfold
<1>3. 0 \in 0..Len(<< >>)
  BY <1>1
<1>4. QED
  BY <1>1, <1>2, <1>3

\* Add a block at the end of a chain. The linearization of the new chain is
\* the linearization of the chain, followed by the transactions of the block.
LEMMA LinearizeAppend ==
  ASSUME NEW c \in Seq(Block), NEW b \in Block
  PROVE  Linearize(Append(c, b)) = Linearize(c) \o BlockTxs(b)
<1>1. /\ Len(c) \in Nat
      /\ Append(c, b) \in Seq(Block)
      /\ Len(Append(c, b)) = Len(c) + 1
      /\ \A i \in 1..Len(c) : Append(c, b)[i] = c[i]
      /\ Append(c, b)[Len(c) + 1] = b
  BY LenProperties, AppendProperties
<1>2. PICK f : /\ f = [i \in 0..Len(c) |-> IF i = 0 THEN << >> ELSE f[i - 1] \o BlockTxs(c[i])]
                /\ Linearize(c) = f[Len(c)]
  BY <1>1, LinearizeUnfold
<1>3. PICK g : /\ g = [i \in 0..Len(Append(c, b)) |->
                         IF i = 0 THEN << >> ELSE g[i - 1] \o BlockTxs(Append(c, b)[i])]
                /\ Linearize(Append(c, b)) = g[Len(Append(c, b))]
  BY <1>1, LinearizeUnfold
<1>4. \A i \in 0..Len(c) : g[i] = f[i]
  <2> DEFINE P(i) == i \in 0..Len(c) => g[i] = f[i]
  <2>1. P(0)
    <3>1. 0 \in 0..Len(c) /\ 0 \in 0..Len(Append(c, b))
      BY <1>1, SMT
    <3>2. QED
      BY <1>2, <1>3, <3>1 DEF P
  <2>2. ASSUME NEW i \in Nat, P(i) PROVE P(i + 1)
    <3> USE <2>2
    <3> SUFFICES ASSUME i + 1 \in 0..Len(c) PROVE g[i + 1] = f[i + 1]
      BY DEF P
    <3>1. /\ i \in 0..Len(c)
          /\ i + 1 \in 1..Len(c)
          /\ i + 1 \in 0..Len(Append(c, b))
          /\ i + 1 # 0
          /\ (i + 1) - 1 = i
      BY <1>1, SMT
    <3>2. g[i + 1] = g[i] \o BlockTxs(Append(c, b)[i + 1])
      BY <1>3, <3>1
    <3>3. f[i + 1] = f[i] \o BlockTxs(c[i + 1])
      BY <1>2, <3>1
    <3>4. QED
      BY <1>1, <3>1, <3>2, <3>3 DEF P
  <2>3. \A i \in Nat : P(i)
    BY <2>1, <2>2, NatInduction
  <2>4. \A i \in 0..Len(c) : i \in Nat
    BY <1>1, SMT
  <2>5. QED
    BY <2>3, <2>4 DEF P
<1>5. g[Len(c) + 1] = g[Len(c)] \o BlockTxs(Append(c, b)[Len(c) + 1])
  <2>1. /\ Len(c) + 1 \in 0..Len(Append(c, b))
        /\ Len(c) + 1 # 0
        /\ (Len(c) + 1) - 1 = Len(c)
    BY <1>1, SMT
  <2>2. QED
    BY <1>3, <2>1
<1>6. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5

\* The linearization of a chain is a sequence of transactions.
LEMMA LinearizeType ==
  ASSUME NEW c \in Seq(Block)
  PROVE  Linearize(c) \in Seq(Tx)
<1> DEFINE P(s) == Linearize(s) \in Seq(Tx)
<1>1. P(<< >>)
  BY LinearizeEmpty, EmptySeq DEF P
<1>2. \A s \in Seq(Block), e \in Block : P(s) => P(Append(s, e))
  <2> SUFFICES ASSUME NEW s \in Seq(Block), NEW e \in Block, P(s) PROVE P(Append(s, e))
    OBVIOUS
  <2>1. Linearize(Append(s, e)) = Linearize(s) \o BlockTxs(e)
    BY LinearizeAppend
  <2>2. BlockTxs(e) \in Seq(Tx)
    BY BlockTxsType
  <2>3. QED
    BY <2>1, <2>2, ConcatProperties DEF P
<1>3. \A s \in Seq(Block) : P(s)
  BY <1>1, <1>2, SequencesInductionAppend
<1>4. QED
  BY <1>3 DEF P

\* The linearization of the concatenation of two chains is the concatenation
\* of their linearizations.
LEMMA LinearizeConcat ==
  ASSUME NEW c \in Seq(Block), NEW d \in Seq(Block)
  PROVE  Linearize(c \o d) = Linearize(c) \o Linearize(d)
<1> DEFINE P(s) == Linearize(c \o s) = Linearize(c) \o Linearize(s)
<1>1. Linearize(c) \in Seq(Tx)
  BY LinearizeType
<1>2. P(<< >>)
  <2>1. << >> \in Seq(Block)
    BY EmptySeq
  <2>2. c \o << >> = c /\ Linearize(c) \o << >> = Linearize(c)
    BY <1>1, <2>1, ConcatEmptySeq
  <2>3. QED
    BY <2>2, LinearizeEmpty DEF P
<1>3. \A s \in Seq(Block), e \in Block : P(s) => P(Append(s, e))
  <2> SUFFICES ASSUME NEW s \in Seq(Block), NEW e \in Block, P(s) PROVE P(Append(s, e))
    OBVIOUS
  <2>1. << e >> \in Seq(Block) /\ c \o s \in Seq(Block) /\ Append(s, e) \in Seq(Block)
    BY ConcatProperties, AppendProperties, EmptySeq
  <2>2. c \o Append(s, e) = Append(c \o s, e)
    BY <2>1, AppendIsConcat, ConcatAssociative
  <2>3. Linearize(Append(c \o s, e)) = Linearize(c \o s) \o BlockTxs(e)
    BY <2>1, LinearizeAppend
  <2>4. Linearize(Append(s, e)) = Linearize(s) \o BlockTxs(e)
    BY LinearizeAppend
  <2>5. /\ Linearize(c) \in Seq(Tx)
        /\ Linearize(s) \in Seq(Tx)
        /\ BlockTxs(e) \in Seq(Tx)
    BY LinearizeType, BlockTxsType
  <2>6. (Linearize(c) \o Linearize(s)) \o BlockTxs(e) = Linearize(c) \o (Linearize(s) \o BlockTxs(e))
    BY <2>5, ConcatAssociative
  <2>7. QED
    BY <2>2, <2>3, <2>4, <2>6 DEF P
<1>4. \A s \in Seq(Block) : P(s)
  BY <1>2, <1>3, SequencesInductionAppend
<1>5. QED
  BY <1>4 DEF P

\* If a chain is a prefix of another chain, its linearization is a prefix of
\* the linearization of the other chain.
LEMMA LinearizePrefix ==
  ASSUME NEW c \in Seq(Block), NEW c2 \in Seq(Block), IsPrefix(c, c2)
  PROVE  IsPrefix(Linearize(c), Linearize(c2))
<1>1. /\ Len(c) \in Nat
      /\ Len(c2) \in Nat
      /\ Len(c) <= Len(c2)
      /\ SubSeq(c2, 1, Len(c)) = c
  BY LenProperties DEF IsPrefix
<1> DEFINE d == SubSeq(c2, Len(c) + 1, Len(c2))
<1>2. d \in Seq(Block)
  <2>1. \A i \in (Len(c) + 1)..Len(c2) : c2[i] \in Block
    BY <1>1, ElementOfSeq, SMT
  <2>2. QED
    BY <1>1, <2>1, SubSeqProperties, SMT
<1>3. c2 = c \o d
  <2>1. /\ 1 \in 1..(Len(c2) + 1)
        /\ Len(c) \in 1 - 1..Len(c2)
        /\ Len(c2) \in Len(c)..Len(c2)
    BY <1>1, SMT
  <2>2. SubSeq(c2, 1, Len(c)) \o SubSeq(c2, Len(c) + 1, Len(c2)) = SubSeq(c2, 1, Len(c2))
    BY <2>1, ConcatAdjacentSubSeq
  <2>3. QED
    BY <1>1, <2>2, SubSeqFull
<1>4. Linearize(c2) = Linearize(c) \o Linearize(d)
  BY <1>2, <1>3, LinearizeConcat
<1>5. Linearize(c) \in Seq(Tx) /\ Linearize(d) \in Seq(Tx)
  BY <1>2, LinearizeType
<1>6. QED
  BY <1>4, <1>5, PrefixConcat

\* The linearization of the chain with the genesis block alone is empty.
LEMMA LinearizeGenesis == Linearize(<< Genesis >>) = << >>
<1>1. << >> \in Seq(Block) /\ Genesis \in Block
  BY EmptySeq, GenesisInBlock
<1>2. << Genesis >> = Append(<< >>, Genesis)
  BY <1>1, AppendIsConcat, ConcatEmptySeq
<1>3. Linearize(Append(<< >>, Genesis)) = Linearize(<< >>) \o BlockTxs(Genesis)
  BY <1>1, LinearizeAppend
<1>4. << >> \o BlockTxs(Genesis) = << >>
  BY EmptySeq DEF BlockTxs, Genesis
<1>5. QED
  BY <1>2, <1>3, <1>4, LinearizeEmpty

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
