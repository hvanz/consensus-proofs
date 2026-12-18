---------------------------- MODULE SimplexMCBase ----------------------------
(***************************************************************************)
(* Finite replacements for the models of TLC. Each replacement gives the   *)
(* same successor states, or the same truth value, as the operator of      *)
(* SimplexAsync that it replaces.                                          *)
(***************************************************************************)
EXTENDS SimplexAsync

\* The notarized blockchains of height h in M. Each block b_i with i >= 1 of
\* such a chain has a notarization in M, so M has a vote for b_i. Thus the
\* set holds each chain c with NotarizedChain(M, c) and Len(c) = h + 1.
RECURSIVE NotarizedChainsOfHeight(_, _)
NotarizedChainsOfHeight(M, h) ==
  IF h = 0 THEN {<< Genesis >>}
  ELSE LET Bs == {m.block : m \in {m \in M : m.type = "vote" /\ m.h = h}}
       IN UNION {{c \o << b >> :
                    b \in {b \in Bs : /\ FitsAt(c \o << b >>, h, b)
                                      /\ HasNotarization(M, h, b)}} :
                   c \in NotarizedChainsOfHeight(M, h - 1)}

\* The replacement of NextIterationChains(p). The guard of NextIteration
\* needs a notarized blockchain c of height iteration[p]. The chain c2 is
\* such a chain if p is the next leader, and the step does not read c2
\* otherwise. Thus a choice of c2 in this set gives each successor state.
MCNextIterationChains(p) == NotarizedChainsOfHeight(view[p], iteration[p])

\* The replacement of Outputs(M). A finalized blockchain of height h >= 1
\* needs a finalization for h, so M has a finalize vote for h.
MCOutputs(M) ==
  {Linearize(c) :
     c \in {c \in UNION {NotarizedChainsOfHeight(M, h) :
                           h \in {0} \cup {m.h : m \in {m \in M : m.type = "finalize"}}} :
              FinalizedChain(M, c)}}

=============================================================================
