/-
The asynchronous specification of Algorithm 1, with L34 in a different step
from L46 to L50.

This specification has four changes from the untimed specification:

1. The step of L46 to L50 is two actions. `quorumAny` does L34 and L35.
   `onTimeoutPrecommitAt` does L46 to L50. A timed specification must split
   them.
2. The variable `pc` gives the state of the precommit timer of each process
   and each round. `off` means that L34 did not fire. `on` means that the
   timer runs. `done` means that the timer expired.
3. L34 and L48 read a set `E` of precommits of round `r` that the step
   chooses. `E` is the model of the precommits that the process received.
4. `WaitForValid` is an action of its own, `waitForValidStep`, and
   `proposeAsync` does not change `valid`.

The six other actions are the actions of the untimed specification, and they
do not change `pc`.
-/
import Spec.Spec

namespace FastTendermintLean.Async

open Classical

variable {P V : Type}

/-- The state of the precommit timer of one round. -/
inductive PcState where
  | off
  | on
  | done
  deriving DecidableEq, Repr

/-- The state: the state of the untimed specification and the timers `pc`. -/
structure State (P V : Type) extends Spec.State P V where
  pc : P → Nat → PcState

def Init (s : State P V) : Prop :=
  Spec.Init s.toState ∧ ∀ p r, s.pc p r = .off

variable (M : Model P V)

/-- The precommits of round `r` in `S`. -/
def PrecommitsOf (S : Set (Msg P V)) (r : Nat) : Set (Msg P V) :=
  fun m => m ∈ S ∧ ∃ q x, m = Msg.precommit q r x

/-- The condition of L48 for the set `E` of precommits. -/
def LearnsAtIn (E : Set (Msg P V)) (s : State P V) (p : P) (r : Nat) : Prop :=
  (r : Int) > (s.valid p).round ∧ ∃ v, M.SmallIn E r (some v)

/-- The test of L47 at the expiry of the timer of round `r`. -/
def TimeoutTest (s : State P V) (p : P) (r : Nat) : Prop :=
  r ≥ s.round p ∧ s.decision p = none

/-- The actions. -/
inductive Action (P V : Type) where
  /-- L8 and L11 to L15. -/
  | proposeAsync (p : P) (v : V)
  /-- L39 to L41, with the pair `(r, v)` of L41. -/
  | waitForValidStep (p : P) (r : Nat) (v : V)
  /-- L34 and L35 for round `r`, with the received precommits `E`. -/
  | quorumAny (p : P) (r : Nat) (E : Set (Msg P V))
  /-- L46 to L50 for the timer of round `r`. L48 reads `E`. `w` is the value
  of L49, or `none` if L48 is false. -/
  | onTimeoutPrecommitAt (p : P) (r : Nat) (E : Set (Msg P V)) (w : Option V)
  | freshProposal (p : P) (v : V)
  | reProposal (p : P) (v : V) (vr : Nat)
  | observation (p : P) (v : V)
  | onTimeoutPropose (p : P)
  | decision (p : P) (v : V)
  | faultyStep (p : P) (m : Msg P V)

/-- The enabling condition of an action. -/
def enabled : Action P V → State P V → Prop
  | .proposeAsync p v, s =>
      M.Correct p
      ∧ ¬ Spec.Proposed s.toState p (s.round p)                 -- L5 runs once
      ∧ M.proposer (s.round p) = p                              -- L8
      ∧ ((s.valid p).value = none → M.validate v)               -- L11, L12
      ∧ (∀ w, (s.valid p).value = some w → v = w)               -- L13, L14
  | .waitForValidStep p r v, s =>
      M.Correct p
      ∧ M.proposer (s.round p) = p                              -- L8
      ∧ 0 < s.round p                                           -- L9
      ∧ ¬ Spec.Proposed s.toState p (s.round p)                 -- L5 runs once
      ∧ (s.valid p).round < (s.round p : Int) - 1               -- L39: while
      ∧ r < s.round p                                           -- L40: round_p > r
      ∧ (r : Int) > (s.valid p).round                           -- L40: r > valid_p.round
      ∧ M.SmallIn s.sent r (some v)                             -- L40
  | .quorumAny p r E, s =>
      M.Correct p
      ∧ s.pc p r = .off                                         -- L34: for the first time
      ∧ r ≥ s.round p                                           -- L34: with
      ∧ E ⊆ PrecommitsOf s.sent r
      ∧ M.LargeAnyIn E r                                        -- L34
  | .onTimeoutPrecommitAt p r E w, s =>
      M.Correct p
      ∧ s.pc p r = .on                                          -- L46: the timer expires
      ∧ (TimeoutTest s p r →                                    -- L47
          E ⊆ PrecommitsOf s.sent r
          ∧ M.LargeAnyIn E r                                    -- the precommits of L34
          ∧ (LearnsAtIn M E s p r → ∃ v, w = some v ∧ M.SmallIn E r (some v))  -- L48
          ∧ (¬ LearnsAtIn M E s p r → w = none))
  | .freshProposal p v, s => Spec.enabled M (.freshProposal p v) s.toState
  | .reProposal p v vr, s => Spec.enabled M (.reProposal p v vr) s.toState
  | .observation p v, s => Spec.enabled M (.observation p v) s.toState
  | .onTimeoutPropose p, s => Spec.enabled M (.onTimeoutPropose p) s.toState
  | .decision p v, s => Spec.enabled M (.decision p v) s.toState
  | .faultyStep p m, s => Spec.enabled M (.faultyStep p m) s.toState

variable [DecidableEq P]

/-- The update of the timer of round `r` of `p`. -/
def setPc (pc : P → Nat → PcState) (p : P) (r : Nat) (x : PcState) : P → Nat → PcState :=
  Function.update pc p (Function.update (pc p) r x)

/-- The state after an action. -/
noncomputable def effect : Action P V → State P V → State P V
  | .proposeAsync p v, s =>
      { s with sent := s.sent ∪ {Msg.proposal p (s.round p) v (s.valid p).round} }   -- L15
  | .waitForValidStep p r v, s =>
      { s with valid := Function.update s.valid p ⟨r, some v⟩ }                       -- L41
  | .quorumAny p r _, s =>
      { s with pc := setPc s.pc p r .on }                                             -- L35
  | .onTimeoutPrecommitAt p r _ w, s =>
      if TimeoutTest s p r then
        { toState := Spec.effect M (.onTimeoutPrecommit p r w) s.toState              -- L48 to L50
          pc := setPc s.pc p r .done }
      else
        { s with pc := setPc s.pc p r .done }
  | .freshProposal p v, s => { s with toState := Spec.effect M (.freshProposal p v) s.toState }
  | .reProposal p v vr, s => { s with toState := Spec.effect M (.reProposal p v vr) s.toState }
  | .observation p v, s => { s with toState := Spec.effect M (.observation p v) s.toState }
  | .onTimeoutPropose p, s => { s with toState := Spec.effect M (.onTimeoutPropose p) s.toState }
  | .decision p v, s => { s with toState := Spec.effect M (.decision p v) s.toState }
  | .faultyStep p m, s => { s with toState := Spec.effect M (.faultyStep p m) s.toState }

/-- The next-state relation. -/
def Next (s s' : State P V) : Prop :=
  ∃ a, enabled M a s ∧ s' = effect M a s

/-- The reachable states. -/
inductive Reachable : State P V → Prop where
  | init {s} : Init s → Reachable s
  | step {s s'} : Reachable s → Next M s s' → Reachable s'

end FastTendermintLean.Async
