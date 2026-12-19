/-
The constants, the messages and the quorums of Fast Tendermint, for one
height.

The protocol is Algorithm 1 of the paper "Fast Tendermint: Speeding Up a
Foundational Consensus Protocol", version 2. "L18" is line 18 of Algorithm 1.
"Sec 2" is Section 2 of the paper.
-/
import Prelude.Count
import Prelude.Set
import Prelude.Update

namespace FastTendermintLean

/-- The step of a process (L2). -/
inductive Step where
  | propose
  | precommit
  deriving DecidableEq, Repr

/-- A message (Sec 3). A round is a `Nat`. The valid round `vr` of a proposal
is an `Int`, because `-1` means that the proposal has no valid round. The
payload `none` of a precommit is `nil` (L22). Sec 4 assumes that `id` is
collision resistant, so a message carries the value and not its `id`. -/
inductive Msg (P V : Type) where
  /-- `⟨PROPOSAL, round, value, vr⟩` of L15. -/
  | proposal (sender : P) (round : Nat) (value : V) (vr : Int)
  /-- `⟨PRECOMMIT, round, id(v)⟩` of L20, L22, L28, L30 and L44. -/
  | precommit (sender : P) (round : Nat) (value : Option V)
  deriving DecidableEq

namespace Msg

variable {P V : Type}

/-- The sender of a message. Sec 2 assumes a PKI, so the sender is known. -/
def sender : Msg P V → P
  | proposal p .. => p
  | precommit p .. => p

/-- The round of a message. -/
def round : Msg P V → Nat
  | proposal _ r .. => r
  | precommit _ r .. => r

/-- A message that a process can sign: the valid round of a proposal is `-1`
or a round. -/
def WellFormed : Msg P V → Prop
  | proposal _ _ _ vr => -1 ≤ vr
  | precommit .. => True

end Msg

/-- The pair `valid_p` of L4: a round and a value. The initial pair is
`(-1, nil)`. -/
structure ValidPair (V : Type) where
  round : Int
  value : Option V
  deriving DecidableEq

/-- The pair `(-1, nil)` of L4. -/
def ValidPair.none {V : Type} : ValidPair V := ⟨-1, Option.none⟩

/-- The constants of one height, and the assumptions on them (Sec 2 and
Sec 3).

The list `procs` holds each process one time, so `n` is its length. A set of
processes is a predicate, and its cardinality is its count in `procs`. Each
value of `V` is a value that a height can decide. `nil` is `none : Option V`,
so it is not a value. -/
structure Model (P V : Type) where
  /-- The processes, each one time (Sec 2: "a system of n processes"). -/
  procs : List P
  procs_nodup : procs.Nodup
  mem_procs : ∀ p, p ∈ procs
  /-- The faulty processes (Sec 2: "at most f processes may be Byzantine"). -/
  faulty : P → Prop
  /-- The fault bound. -/
  f : Nat
  faultBound : count procs faulty ≤ f
  /-- Sec 2: "Fast Tendermint requires n > 5f". -/
  resilience : procs.length > 5 * f
  /-- The predicate `validate()` of Sec 2 and L19. -/
  validate : V → Prop
  validNonEmpty : ∃ v, validate v
  /-- The proposer of each round (Sec 3). -/
  proposer : Nat → P

namespace Model

variable {P V : Type} (M : Model P V)

/-- Sec 2: "correct processes follow the protocol". -/
def Correct (p : P) : Prop := ¬ M.faulty p

/-- The number of processes. -/
def n : Nat := M.procs.length

/-- The cardinality of a set of processes. -/
noncomputable def card (S : P → Prop) : Nat := count M.procs S

/-! ## Quorums over a set of messages

The quorums of Algorithm 1 count distinct senders. `E` is a set of messages:
`sent` in the untimed specifications, and the messages that a process received
in the timed specification. -/

/-- The senders of a precommit with the payload `x` in round `r`. -/
def SendersIn (E : Set (Msg P V)) (r : Nat) (x : Option V) : P → Prop :=
  fun q => Msg.precommit q r x ∈ E

/-- The senders of a precommit of round `r` with each payload. This is the `*`
of L34, which includes `nil`. -/
def AnySendersIn (E : Set (Msg P V)) (r : Nat) : P → Prop :=
  fun q => ∃ x, Msg.precommit q r x ∈ E

/-- L24, L32, L40 and L48: `2f + 1 ⟨PRECOMMIT, r, id(v)⟩`. -/
def SmallIn (E : Set (Msg P V)) (r : Nat) (x : Option V) : Prop :=
  M.card (SendersIn E r x) ≥ 2 * M.f + 1

/-- L36: `n - f ⟨PRECOMMIT, r, id(v)⟩`. -/
def LargeIn (E : Set (Msg P V)) (r : Nat) (x : Option V) : Prop :=
  M.card (SendersIn E r x) ≥ M.n - M.f

/-- L34: `n - f ⟨PRECOMMIT, r, *⟩`. -/
def LargeAnyIn (E : Set (Msg P V)) (r : Nat) : Prop :=
  M.card (AnySendersIn E r) ≥ M.n - M.f

end Model

end FastTendermintLean
