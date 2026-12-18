-------------------------- MODULE SimplexAsyncBlocks --------------------------
(***************************************************************************)
(* The facts about the recursive definitions of the Async level: the set   *)
(* of the blocks (BlocksOfDepth) and the linearization of a chain          *)
(* (Linearize). The proofs of the other modules cite these facts.          *)
(*                                                                         *)
(* This module does not extend SequenceTheorems. In tlapm, the theorems    *)
(* NatInductiveDef and FiniteNatInductiveDef fail in a module that         *)
(* extends both NaturalsInduction and SequenceTheorems.                    *)
(***************************************************************************)
EXTENDS SimplexAsync, NaturalsInduction, TLAPS

(***************************************************************************)
(* The blocks                                                              *)
(***************************************************************************)

\* This lemma unfolds the recursive function BlocksOfDepth.
LEMMA BlocksOfDepthDef ==
  \A d \in Nat :
    BlocksOfDepth[d] =
      IF d = 0 THEN {Genesis} \cup {Dummy(h) : h \in Nat}
      ELSE BlocksNext(BlocksOfDepth[d - 1])
<1>1. NatInductiveDefHypothesis(BlocksOfDepth, {Genesis} \cup {Dummy(h) : h \in Nat},
        LAMBDA v, n : BlocksNext(v))
  BY DEF NatInductiveDefHypothesis, BlocksOfDepth
<1>2. NatInductiveDefConclusion(BlocksOfDepth, {Genesis} \cup {Dummy(h) : h \in Nat},
        LAMBDA v, n : BlocksNext(v))
  BY ONLY <1>1, NatInductiveDef
<1>3. QED
  BY <1>2 DEF NatInductiveDefConclusion

\* A block is the genesis block, a dummy block, or a block with a parent chain
\* and a list of transactions.
BlockShape(b) ==
  \/ b = Genesis
  \/ \E h \in Nat : b = Dummy(h)
  \/ \E h \in Nat : \E parent : \E txs \in Seq(Tx) : b = MakeBlock(h, parent, txs)

LEMMA BlocksOfDepthShape == \A d \in Nat : \A b \in BlocksOfDepth[d] : BlockShape(b)
<1> DEFINE P(d) == \A b \in BlocksOfDepth[d] : BlockShape(b)
<1>1. P(0)
  BY BlocksOfDepthDef DEF P, BlockShape
<1>2. ASSUME NEW d \in Nat, P(d) PROVE P(d + 1)
  <2>1. d + 1 \in Nat /\ d + 1 # 0 /\ d + 1 - 1 = d
    OBVIOUS
  <2>2. BlocksOfDepth[d + 1] = BlocksNext(BlocksOfDepth[d])
    BY <2>1, BlocksOfDepthDef
  <2>3. QED
    BY <1>2, <2>2 DEF P, BlockShape, BlocksNext, MakeBlock
<1>3. QED
  BY <1>1, <1>2, NatInduction DEF P

LEMMA BlockCases == \A b \in Block : BlockShape(b)
BY BlocksOfDepthShape DEF Block

LEMMA GenesisInBlock == Genesis \in Block
<1>1. 0 \in Nat
  OBVIOUS
<1>2. Genesis \in BlocksOfDepth[0]
  BY <1>1, BlocksOfDepthDef
<1>3. QED
  BY <1>1, <1>2 DEF Block

(***************************************************************************)
(* The linearization                                                       *)
(***************************************************************************)

\* This lemma unfolds the recursive function inside Linearize. For a chain c,
\* there is a function f that gives the concatenation of the transactions of
\* the first i blocks. The value Linearize(c) is the value of f for all
\* blocks.
LEMMA LinearizeUnfold ==
  ASSUME NEW c, Len(c) \in Nat
  PROVE  \E f : /\ f = [i \in 0..Len(c) |->
                          IF i = 0 THEN << >> ELSE f[i - 1] \o BlockTxs(c[i])]
                /\ Linearize(c) = f[Len(c)]
<1> DEFINE F == CHOOSE g : g = [i \in 0..Len(c) |-> IF i = 0 THEN << >> ELSE g[i - 1] \o BlockTxs(c[i])]
<1>1. FiniteNatInductiveDefHypothesis(F, << >>, LAMBDA v, i : v \o BlockTxs(c[i]), 0, Len(c))
  BY DEF FiniteNatInductiveDefHypothesis, F
<1>2. FiniteNatInductiveDefConclusion(F, << >>, LAMBDA v, i : v \o BlockTxs(c[i]), 0, Len(c))
  BY <1>1, FiniteNatInductiveDef
<1>3. Linearize(c) = F[Len(c)]
  BY DEF Linearize, F
<1>4. QED
  BY <1>2, <1>3 DEF FiniteNatInductiveDefConclusion

=============================================================================
\* Modification History
\* Created Dec 18 2026 by hvanz (Hernán Vanzetto)
