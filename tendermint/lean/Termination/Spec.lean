/-
The specification with fairness of the `PartialSync` layer, and the
statements of the termination proof.

A behavior is a function `Nat → State`. `Spec` says that a behavior starts in
an initial state, that each step is a `Next` step or a stutter, and that the
behavior is fair. `Fairness` gives weak fairness to each family of actions of
an honest validator, and to `tick`.

Each main statement is a `Prop` that a behavior satisfies. Its proof is a
theorem that takes `Spec`. The predicates that the statements read come
first.
-/
import PartialSync.Spec
import Async.Model
import Prelude.Temporal

namespace TendermintLean.Termination

open TendermintLean.PartialSync TendermintLean.Temporal
open TendermintLean.Byzantine (Context FaultModel)
open TendermintLean.Async (Weighting)

variable {Validator Value : Type}

/-! ## Families of actions -/

/-- This type lists the families of actions that are weakly fair. A family
holds the actions with the same constructor and the same validator, and for
`skipRound` also the same round. `tick` is a family of its own. A faulty step
is in no family. -/
inductive Family (Validator : Type) where
  -- The proposals of `p`.
  | propose (p : Validator)
  -- The expiry of the propose timer of `p`.
  | onTimeoutPropose (p : Validator)
  -- The prevotes of `p` on a proposal with no polka round.
  | onProposalNoPOL (p : Validator)
  -- The prevotes of `p` on a proposal with a polka round.
  | onProposalWithPOL (p : Validator)
  -- The start of the prevote timer of `p`.
  | scheduleTimeoutPrevote (p : Validator)
  -- The locks and the precommits of `p` on a polka in the prevote step.
  | onPrevoteQuorumValueFirstTime (p : Validator)
  -- The updates of the valid value of `p` after the prevote step.
  | onPrevoteQuorumValueLateUpdate (p : Validator)
  -- The nil precommits of `p` on a nil polka.
  | onPrevoteQuorumNil (p : Validator)
  -- The expiry of the prevote timer of `p`.
  | onTimeoutPrevote (p : Validator)
  -- The start of the precommit timer of `p`.
  | scheduleTimeoutPrecommit (p : Validator)
  -- The decisions of `p`.
  | onPrecommitQuorumValue (p : Validator)
  -- The expiry of the precommit timer of `p`.
  | onTimeoutPrecommit (p : Validator)
  -- The skips of `p` to round `r`.
  | skipRound (p : Validator) (r : Nat)
  -- The deliveries to `p`.
  | deliver (p : Validator)
  -- The clock ticks.
  | tick

/-- This function gives the validator of a family. `tick` has none. -/
def Family.agent : Family Validator → Option Validator
  | .propose p | .onTimeoutPropose p | .onProposalNoPOL p | .onProposalWithPOL p
  | .scheduleTimeoutPrevote p | .onPrevoteQuorumValueFirstTime p
  | .onPrevoteQuorumValueLateUpdate p | .onPrevoteQuorumNil p | .onTimeoutPrevote p
  | .scheduleTimeoutPrecommit p | .onPrecommitQuorumValue p | .onTimeoutPrecommit p
  | .skipRound p _ | .deliver p => some p
  | .tick => none

/-- This function gives the family of an action. A faulty step has none. -/
def familyOf : Action Validator Value → Option (Family Validator)
  | .propose p _ => some (.propose p)
  | .onTimeoutPropose p => some (.onTimeoutPropose p)
  | .onProposalNoPOL p _ => some (.onProposalNoPOL p)
  | .onProposalWithPOL p _ => some (.onProposalWithPOL p)
  | .scheduleTimeoutPrevote p => some (.scheduleTimeoutPrevote p)
  | .onPrevoteQuorumValueFirstTime p _ => some (.onPrevoteQuorumValueFirstTime p)
  | .onPrevoteQuorumValueLateUpdate p _ => some (.onPrevoteQuorumValueLateUpdate p)
  | .onPrevoteQuorumNil p => some (.onPrevoteQuorumNil p)
  | .onTimeoutPrevote p => some (.onTimeoutPrevote p)
  | .scheduleTimeoutPrecommit p => some (.scheduleTimeoutPrecommit p)
  | .onPrecommitQuorumValue p _ => some (.onPrecommitQuorumValue p)
  | .onTimeoutPrecommit p => some (.onTimeoutPrecommit p)
  | .skipRound p r => some (.skipRound p r)
  | .deliver p => some (.deliver p)
  | .faultyStep _ _ _ => none
  | .tick => some .tick

/-! ## The specification -/

section Specification

variable [ctx : Context Validator Value] [DecidableEq Validator] [DecidableEq Value]

/-- A family is enabled in `s` if one of its actions is legal and enabled in
`s`, and that action changes the state. -/
def FamEnabled (T : Timing) (F : FaultModel Validator) (f : Family Validator)
    (s : State Validator Value) : Prop :=
  ∃ a, familyOf a = some f ∧ legal F a ∧ enabled T F a s ∧ effect T a s ≠ s

/-- A step of a family is a step by one of its actions that changes the
state. -/
def FamStep (T : Timing) (F : FaultModel Validator) (f : Family Validator)
    (s s' : State Validator Value) : Prop :=
  ∃ a, familyOf a = some f ∧ legal F a ∧ enabled T F a s ∧ s' = effect T a s ∧ s' ≠ s

/-- This definition is the fairness condition. Each family of an honest
validator, and `tick`, is weakly fair. -/
def Fairness (T : Timing) (W : Weighting Validator) (σ : Nat → State Validator Value) :
    Prop :=
  ∀ f : Family Validator, (∀ p ∈ f.agent, p ∉ W.faulty) →
    WeakFair σ (FamEnabled T W.toFaultModel f) (FamStep T W.toFaultModel f)

/-- This definition is the specification. The behavior starts in an initial
state, each step is a `Next` step or leaves the state unchanged, and the
behavior is fair. -/
def Spec (T : Timing) (W : Weighting Validator) (σ : Nat → State Validator Value) :
    Prop :=
  Init T (σ 0)
  ∧ (∀ i, Next T W.toFaultModel (σ i) (σ (i + 1)) ∨ σ (i + 1) = σ i)
  ∧ Fairness T W σ

end Specification

/-! ## Predicates -/

section Predicates

variable [ctx : Context Validator Value]

/-- The validator `p` has decided. -/
def HasDecided (p : Validator) (s : State Validator Value) : Prop :=
  (s.locals p).decision ≠ none

/-- An honest validator has decided. -/
def SomeCorrectDecided (W : Weighting Validator) (s : State Validator Value) : Prop :=
  ∃ c, c ∉ W.faulty ∧ HasDecided c s

/-- Each honest validator has decided. -/
def AllCorrectDecided (W : Weighting Validator) (s : State Validator Value) : Prop :=
  ∀ c, c ∉ W.faulty → HasDecided c s

/-- The validator `p` has sent a precommit for the value `v` at round `r`. -/
def VotedPrecommit (s : State Validator Value) (p : Validator) (v : Value) (r : Nat) :
    Prop :=
  precommitMsg p r (some v) ∈ sent s

/-- This definition orders two optional rounds. `none` is below each round,
and a round is not below `none`. -/
def RoundLeOpt : Option Nat → Option Nat → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => a ≤ b

/-- The three timeouts of round `r` are each above `2 * delta`. -/
def Lemma5Timeouts (T : Timing) (r : Nat) : Prop :=
  2 * T.delta < T.propose r ∧ 2 * T.delta < T.prevote r ∧ 2 * T.delta < T.precommit r

/-- The honest validator `p` entered round `r` now, no honest validator is
above round `r`, and no honest validator entered round `r` before now. -/
def FirstToEnter (W : Weighting Validator) (p : Validator) (r : Nat)
    (s : State Validator Value) : Prop :=
  s.enteredAt p r = some s.now
  ∧ (∀ c, c ∉ W.faulty → (s.locals c).round ≤ r)
  ∧ (∀ c, c ∉ W.faulty → ∀ t ∈ s.enteredAt c r, s.now ≤ t)

/-- This definition is the hypothesis of the round lemma. The time is after
GST, and after GST plus the precommit timeout of the previous round. `p` is
the first honest validator in round `r > 0`. The proposer of round `r` is
honest, and its valid round is at or above each honest lock round. The
timeouts of round `r` are long enough. -/
def Lemma5Hyp (T : Timing) (W : Weighting Validator) (p : Validator) (r : Nat)
    (s : State Validator Value) : Prop :=
  T.gst < s.now
  ∧ T.gst + T.precommit (r - 1) ≤ s.now
  ∧ 0 < r
  ∧ FirstToEnter W p r s
  ∧ ctx.proposer r ∉ W.faulty
  ∧ (∀ c, c ∉ W.faulty →
      RoundLeOpt (s.locals c).locked.round (s.locals (ctx.proposer r)).valid.round)
  ∧ Lemma5Timeouts T r

/-- Some honest validator satisfies the hypothesis of the round lemma for some
round. -/
def GoodRoundExists (T : Timing) (W : Weighting Validator) (s : State Validator Value) :
    Prop :=
  ∃ p, p ∉ W.faulty ∧ ∃ r, Lemma5Hyp T W p r s

/-- A lock blocks the proposal of round `r`. The proposer of round `r` sent a
proposal for `v` with the polka round `vr`. An honest validator precommitted
another value `w` at a round `lr` between `vr` and `r`, at or after the entry
of `p` into round `r`. -/
def BlockingLockDuring (W : Weighting Validator) (p : Validator) (r : Nat)
    (s : State Validator Value) : Prop :=
  ∃ v w : Value, ∃ vr : Option Nat, ∃ c, c ∉ W.faulty ∧ ∃ lr : Nat,
    Byzantine.proposalMsg (ctx.proposer r) r v vr ∈ sent s
    ∧ (∀ x ∈ vr, x < lr)
    ∧ lr < r
    ∧ w ≠ v
    ∧ VotedPrecommit s c w lr
    ∧ (∀ e ∈ s.enteredAt p r, ∀ t ∈ s.sentTime (precommitMsg c lr (some w)), e ≤ t)

/-- This definition is the conclusion of the round lemma: a decision, or a
lock that blocks the proposal. -/
def Lemma5BlockingOutcome (W : Weighting Validator) (p : Validator) (r : Nat)
    (s : State Validator Value) : Prop :=
  SomeCorrectDecided W s ∨ BlockingLockDuring W p r s

/-- An honest validator precommitted a value at a round below `r`, after
GST. -/
def PostGSTPriorRoundLock (T : Timing) (W : Weighting Validator) (r : Nat)
    (s : State Validator Value) : Prop :=
  ∃ w : Value, ∃ c, c ∉ W.faulty ∧ ∃ lr, lr < r
    ∧ VotedPrecommit s c w lr
    ∧ ∃ t, s.sentTime (precommitMsg c lr (some w)) = some t ∧ T.gst < t

/-- An honest validator precommitted a value after GST. -/
def SomeLockAfterGST (T : Timing) (W : Weighting Validator) (s : State Validator Value) :
    Prop :=
  ∃ r, PostGSTPriorRoundLock T W r s

/-- An honest validator is above round `b`. -/
def RoundAbove (W : Weighting Validator) (b : Nat) (s : State Validator Value) : Prop :=
  ∃ c, c ∉ W.faulty ∧ b < (s.locals c).round

/-- An honest validator entered round `r` first, now, and each honest lock
round is below `r`. -/
def FreshEntry (W : Weighting Validator) (r : Nat) (s : State Validator Value) : Prop :=
  (∃ p, p ∉ W.faulty ∧ FirstToEnter W p r s)
  ∧ ∀ c, c ∉ W.faulty → (s.locals c).locked.RoundLt r

/-- The valid round of `d` is at or above each honest lock round. -/
def SelDominates (W : Weighting Validator) (d : Validator) (s : State Validator Value) :
    Prop :=
  ∀ c, c ∉ W.faulty →
    RoundLeOpt (s.locals c).locked.round (s.locals d).valid.round

/-- At each fresh entry into a round after GST, `d` dominates. -/
def EntryDominator (T : Timing) (W : Weighting Validator) (d : Validator)
    (s : State Validator Value) : Prop :=
  ∀ r, T.gst < s.now ∧ FreshEntry W r s → SelDominates W d s

/-- From some index on, an honest validator `d` dominates at each fresh
entry. -/
def SomeStableDominator (T : Timing) (W : Weighting Validator)
    (σ : Nat → State Validator Value) : Prop :=
  ∃ d, d ∉ W.faulty ∧ EventuallyAlways σ (EntryDominator T W d)

/-- This definition is the round above which the timeouts and the delivery
bound let the validators catch up. -/
def domCeiling (T : Timing) : Nat :=
  2 * T.delta + T.gst

/-- An honest precommit for a value at a round `rr` above `domCeiling` has two
effects while an honest validator is undecided with a valid round below `rr`:
no honest validator is above round `rr`, and the precommit is at most `delta`
old. -/
def ValidCatchUp (T : Timing) (W : Weighting Validator) (s : State Validator Value) :
    Prop :=
  ∀ x, x ∉ W.faulty → ∀ (rr : Nat) (w : Value),
    (precommitMsg x rr (some w) ∈ sent s
      ∧ domCeiling T < rr
      ∧ ∃ c, c ∉ W.faulty ∧ (s.locals c).valid.RoundLt rr ∧ ¬ HasDecided c s)
    → (∀ c, c ∉ W.faulty → (s.locals c).round ≤ rr)
      ∧ ∀ t ∈ s.sentTime (precommitMsg x rr (some w)), s.now ≤ t + T.delta

/-- An honest precommit for a value at a round `rr` above `domCeiling` that is
more than `delta` old makes each honest validator decided, or valid at a round
at or above `rr`. -/
def HighLockCatchUp (T : Timing) (W : Weighting Validator) (s : State Validator Value) :
    Prop :=
  ∀ x, x ∉ W.faulty → ∀ (rr : Nat) (w : Value),
    (precommitMsg x rr (some w) ∈ sent s
      ∧ domCeiling T < rr
      ∧ ∃ t, s.sentTime (precommitMsg x rr (some w)) = some t ∧ t + T.delta < s.now)
    → ∀ e, e ∉ W.faulty → (∃ y ∈ (s.locals e).valid.round, rr ≤ y) ∨ HasDecided e s

end Predicates

/-! ## The main statements -/

section Statements

variable [ctx : Context Validator Value]

/-- Each honest validator is the proposer of a round above each bound. -/
def EveryHonestProposesAgain (W : Weighting Validator) : Prop :=
  ∀ p, p ∉ W.faulty → ∀ b, ∃ r, b < r ∧ ctx.proposer r = p

/-- If each honest validator proposes again, then each honest validator
eventually decides. -/
def Termination (W : Weighting Validator) (σ : Nat → State Validator Value) : Prop :=
  EveryHonestProposesAgain (Value := Value) W →
    ∀ p, p ∉ W.faulty → ∃ i, ((σ i).locals p).decision ≠ none

/-- If each honest validator proposes again, then an honest validator
eventually decides. -/
def Lemma7Selection (W : Weighting Validator) (σ : Nat → State Validator Value) : Prop :=
  EveryHonestProposesAgain (Value := Value) W → ∃ i, SomeCorrectDecided W (σ i)

/-- One honest decision leads to the decision of each honest validator. -/
def DecisionPropagates (W : Weighting Validator) (σ : Nat → State Validator Value) :
    Prop :=
  LeadsTo σ (SomeCorrectDecided W) (AllCorrectDecided W)

/-- If eventually each honest validator has decided, then each honest validator
eventually decides. -/
def AllDecidedLeadsToEach (W : Weighting Validator) (σ : Nat → State Validator Value) :
    Prop :=
  ∀ p, p ∉ W.faulty → (∃ i, AllCorrectDecided W (σ i)) → ∃ i, HasDecided p (σ i)

/-- Each honest validator is the proposer of a round above each bound. -/
def ProposerRecurrence (W : Weighting Validator) : Prop :=
  ∀ d, d ∉ W.faulty → ∀ b, ∃ r, b < r ∧ ctx.proposer r = d

/-- The timeouts of each round at or above `2 * delta` are long enough. -/
def TimeoutsSufficientBeyond (T : Timing) : Prop :=
  ∀ r, 2 * T.delta ≤ r → Lemma5Timeouts T r

/-- For each bound `b`, eventually an honest validator decides, or eventually
the time is after GST and an honest validator is above round `b`. -/
def ProgressBeyond (T : Timing) (W : Weighting Validator)
    (σ : Nat → State Validator Value) : Prop :=
  ∀ b, (∃ i, SomeCorrectDecided W (σ i))
    ∨ ∃ i, T.gst < (σ i).now ∧ RoundAbove W b (σ i)

/-- The hypothesis of the round lemma leads to a decision or to a lock that
blocks the proposal. -/
def Lemma5OrBlockingLock (T : Timing) (W : Weighting Validator)
    (σ : Nat → State Validator Value) : Prop :=
  ∀ p, p ∉ W.faulty → ∀ r, LeadsTo σ (Lemma5Hyp T W p r) (Lemma5BlockingOutcome W p r)

/-- If good rounds occur infinitely often, then eventually a decision or a
lock after GST occurs. -/
def RecurringResolution (T : Timing) (W : Weighting Validator)
    (σ : Nat → State Validator Value) : Prop :=
  InfOften σ (GoodRoundExists T W) →
    (∃ i, SomeCorrectDecided W (σ i)) ∨ ∃ i, SomeLockAfterGST T W (σ i)

/-- If the timeouts are long enough, `ValidCatchUp` is always true. -/
def ValidCatchUpInv (T : Timing) (W : Weighting Validator)
    (σ : Nat → State Validator Value) : Prop :=
  TimeoutsSufficientBeyond T → ∀ i, ValidCatchUp T W (σ i)

/-- If the timeouts are long enough, `HighLockCatchUp` is always true. -/
def HighLockCatchUpInv (T : Timing) (W : Weighting Validator)
    (σ : Nat → State Validator Value) : Prop :=
  TimeoutsSufficientBeyond T → ∀ i, HighLockCatchUp T W (σ i)

/-- If no honest validator ever decides and the timeouts are long enough, then
a stable dominator exists. -/
def DominatorExists (T : Timing) (W : Weighting Validator)
    (σ : Nat → State Validator Value) : Prop :=
  (∀ i, ¬ SomeCorrectDecided W (σ i)) → TimeoutsSufficientBeyond T →
    SomeStableDominator T W σ

/-- If each honest validator proposes again, the timeouts are long enough and
the rounds progress, then eventually a decision occurs, or good rounds occur
infinitely often. -/
def GoodRoundRecurrence (T : Timing) (W : Weighting Validator)
    (σ : Nat → State Validator Value) : Prop :=
  ProposerRecurrence (Value := Value) W → TimeoutsSufficientBeyond T → ProgressBeyond T W σ →
    (∃ i, SomeCorrectDecided W (σ i)) ∨ InfOften σ (GoodRoundExists T W)

/-- If good rounds occur infinitely often and a lock after GST occurs, then
eventually a decision occurs. -/
def LockRetryTerminates (T : Timing) (W : Weighting Validator)
    (σ : Nat → State Validator Value) : Prop :=
  InfOften σ (GoodRoundExists T W) ∧ (∃ i, SomeLockAfterGST T W (σ i)) →
    ∃ i, SomeCorrectDecided W (σ i)

end Statements

end TendermintLean.Termination
