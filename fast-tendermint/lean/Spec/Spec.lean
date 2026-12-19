/-
The untimed specification of Algorithm 1, for one height.

This specification has no clock, no GST, no bound on the message delay and no
fairness. Each `upon` rule and each function of Algorithm 1 is one action, and
the actions can occur in any order. No rule has priority over another rule.
The safety proofs are about the reachable states.

These choices add behaviors:

* The timeout of L39 is not modelled, so the update of `WaitForValid` in
  `propose` is optional.
* L44 can occur at each time while a process that is not the proposer is in
  the step `propose`.
* L34 and L35 are part of the step of L46 to L50 (`onTimeoutPrecommit`).

This choice removes behaviors: `getValue()` of L12 returns only a value that
`validate` accepts. The proof of Theorem 4 gets validity from L19, so no proof
uses this choice.

Faulty processes have local variables, but no action and no invariant reads
them. `sent` is one global set. A broadcast also delivers the message to the
sender (Sec 3), so the model has no delivery step.
-/
import Core.Types

namespace FastTendermintLean.Spec

open Classical

variable {P V : Type}

/-- The state. `round`, `step`, `valid` and `decision` are the variables of
L1 to L4. `sent` holds each message that a process sent. -/
structure State (P V : Type) where
  round : P → Nat
  step : P → Step
  valid : P → ValidPair V
  decision : P → Option V
  sent : Set (Msg P V)

/-- L1 to L4, and L7 of `StartRound(0)`. The proposer branch of `StartRound(0)`
is the action `propose`. -/
def Init (s : State P V) : Prop :=
  (∀ p, s.round p = 0) ∧ (∀ p, s.step p = .propose) ∧ (∀ p, s.decision p = none)
    ∧ (∀ p, s.valid p = ValidPair.none) ∧ (∀ m, m ∉ s.sent)

variable (M : Model P V)

/-- The process `p` sent a proposal in round `r`. `StartRound` runs once in a
round, so the proposer of `r` sends at most one proposal there (L5). -/
def Proposed (s : State P V) (p : P) (r : Nat) : Prop :=
  ∃ v vr, Msg.proposal p r v vr ∈ s.sent

/-- The proposal of round `r` from the proposer of `r`, with the value `v` and
the valid round `vr` (L18, L24 and L36). -/
def ProposalFromProposer (r : Nat) (v : V) (vr : Int) : Msg P V :=
  Msg.proposal (M.proposer r) r v vr

/-- L38 to L41, the result of `WaitForValid`. L39 loops, and L41 assigns a
whole pair, so only the last pair counts. Each pair that the loop can end on
has a small quorum in its round, and satisfies L40 for the valid round at the
start of the loop. Thus one update gets each result of the loop. -/
def WaitForValidResult (s : State P V) (p : P) (vp : ValidPair V) : Prop :=
  (s.valid p).round < (s.round p : Int) - 1                     -- L39: while
  ∧ ∃ (r : Nat) (v : V),
      r < s.round p                                             -- L40: round_p > r
      ∧ (r : Int) > (s.valid p).round                           -- L40: r > valid_p.round
      ∧ M.SmallIn s.sent r (some v)                             -- L40
      ∧ vp = ⟨r, some v⟩                                        -- L41

/-- The condition of L48: `2f + 1 ⟨PRECOMMIT, round, id(v)⟩` with
`round > valid_p.round`. -/
def LearnsAt (s : State P V) (p : P) (r : Nat) : Prop :=
  (r : Int) > (s.valid p).round ∧ ∃ v, M.SmallIn s.sent r (some v)

/-- The actions. A parameter of a constructor is a choice of the action. -/
inductive Action (P V : Type) where
  /-- L8 to L15, the proposer branch of `StartRound`, with the valid pair `vp`
  of L11 and the proposed value `v`. -/
  | propose (p : P) (vp : ValidPair V) (v : V)
  /-- L18 to L23, the fresh-proposal rule, on a proposal of the value `v`. -/
  | freshProposal (p : P) (v : V)
  /-- L24 to L31, the re-proposal rule, on a proposal of `v` with the valid
  round `vr`. -/
  | reProposal (p : P) (v : V) (vr : Nat)
  /-- L32 and L33, the observation rule, for the value `v`. -/
  | observation (p : P) (v : V)
  /-- L42 to L45. -/
  | onTimeoutPropose (p : P)
  /-- L34 and L35 with L46 to L50, for the quorum of round `r`. `w` is the
  value of L49, or `none` if L48 is false. -/
  | onTimeoutPrecommit (p : P) (r : Nat) (w : Option V)
  /-- L36 and L37, the decision rule, for the value `v`. -/
  | decision (p : P) (v : V)
  /-- A step of the faulty process `p` that sends `m` (Sec 2). -/
  | faultyStep (p : P) (m : Msg P V)

/-- The payload of the precommit of L20 and L22. -/
noncomputable def freshPayload (s : State P V) (p : P) (v : V) : Option V :=
  if M.validate v ∧ ((s.valid p).round = -1 ∨ (s.valid p).value = some v)   -- L19
  then some v                                                               -- L20
  else none                                                                 -- L22

/-- The condition of L25. -/
def ReAccepts (s : State P V) (p : P) (v : V) (vr : Nat) : Prop :=
  (s.valid p).round ≤ vr ∨ (s.valid p).value = some v

/-- The enabling condition of an action. -/
def enabled : Action P V → State P V → Prop
  | .propose p vp v, s =>
      M.Correct p
      ∧ ¬ Proposed s p (s.round p)                              -- L5 runs once
      ∧ M.proposer (s.round p) = p                              -- L8
      ∧ ((0 < s.round p ∧ WaitForValidResult M s p vp)          -- L9, L10
          ∨ vp = s.valid p)                                     -- L39: the timeout
      ∧ (vp.value = none → M.validate v)                        -- L11, L12
      ∧ (∀ w, vp.value = some w → v = w)                        -- L13, L14
  | .freshProposal p v, s =>
      M.Correct p
      ∧ s.step p = .propose                                     -- L18: while
      ∧ ProposalFromProposer M (s.round p) v (-1) ∈ s.sent      -- L18: upon
  | .reProposal p v vr, s =>
      M.Correct p
      ∧ s.step p = .propose                                     -- L24: while
      ∧ ProposalFromProposer M (s.round p) v vr ∈ s.sent        -- L24: upon
      ∧ vr < s.round p                                          -- L24: with
      ∧ M.SmallIn s.sent vr (some v)                            -- L24
  | .observation p v, s =>
      M.Correct p
      ∧ (s.round p : Int) > (s.valid p).round                   -- L32: with
      ∧ M.SmallIn s.sent (s.round p) (some v)                   -- L32: upon
  | .onTimeoutPropose p, s =>
      M.Correct p
      ∧ M.proposer (s.round p) ≠ p                              -- L16, L17
      ∧ s.step p = .propose                                     -- L43
  | .onTimeoutPrecommit p r w, s =>
      M.Correct p
      ∧ s.decision p = none                                     -- L47
      ∧ M.LargeAnyIn s.sent r                                   -- L34
      ∧ r ≥ s.round p                                           -- L34 and L47
      ∧ (LearnsAt M s p r → ∃ v, w = some v ∧ M.SmallIn s.sent r (some v))   -- L48
      ∧ (¬ LearnsAt M s p r → w = none)
  | .decision p v, s =>
      M.Correct p
      ∧ (∃ r, ProposalFromProposer M r v (-1) ∈ s.sent)         -- L36
      ∧ (∃ rp, M.LargeIn s.sent rp (some v))                    -- L36
  | .faultyStep p m, _ =>
      M.faulty p ∧ m.sender = p ∧ m.WellFormed                  -- Sec 2: PKI

variable [DecidableEq P]

/-- The state after an action. -/
noncomputable def effect : Action P V → State P V → State P V
  | .propose p vp v, s =>
      { s with
        sent := s.sent ∪ {Msg.proposal p (s.round p) v vp.round}           -- L15
        valid := Function.update s.valid p vp }                            -- L41
  | .freshProposal p v, s =>
      { s with
        sent := s.sent ∪ {Msg.precommit p (s.round p) (freshPayload M s p v)}  -- L20, L22
        step := Function.update s.step p .precommit }                      -- L23
  | .reProposal p v vr, s =>
      if ReAccepts s p v vr then                                           -- L25
        { s with
          valid := if (s.valid p).round ≤ vr                               -- L26
                   then Function.update s.valid p ⟨vr, some v⟩             -- L27
                   else s.valid
          sent := s.sent ∪ {Msg.precommit p (s.round p) (some v)}          -- L28
          step := Function.update s.step p .precommit }                    -- L31
      else
        { s with
          sent := s.sent ∪ {Msg.precommit p (s.round p) none}              -- L30
          step := Function.update s.step p .precommit }                    -- L31
  | .observation p v, s =>
      { s with valid := Function.update s.valid p ⟨s.round p, some v⟩ }    -- L33
  | .onTimeoutPropose p, s =>
      { s with
        sent := s.sent ∪ {Msg.precommit p (s.round p) none}                -- L44
        step := Function.update s.step p .precommit }                      -- L45
  | .onTimeoutPrecommit p r w, s =>
      { s with
        valid := match w with                                              -- L48, L49
                 | some v => Function.update s.valid p ⟨r, some v⟩
                 | none => s.valid
        round := Function.update s.round p (r + 1)                         -- L50 into L6
        step := Function.update s.step p .propose }                        -- L50 into L7
  | .decision p v, s =>
      { s with decision := Function.update s.decision p (some v) }         -- L37
  | .faultyStep _ m, s =>
      { s with sent := s.sent ∪ {m} }

/-- The next-state relation. -/
def Next (s s' : State P V) : Prop :=
  ∃ a, enabled M a s ∧ s' = effect M a s

/-- The reachable states. -/
inductive Reachable : State P V → Prop where
  | init {s} : Init s → Reachable s
  | step {s s'} : Reachable s → Next M s s' → Reachable s'

/-- Sec 2: "No two correct processes decide on different values." -/
def Agreement (s : State P V) : Prop :=
  ∀ p q v w, M.Correct p → M.Correct q →
    s.decision p = some v → s.decision q = some w → v = w

/-- Sec 2: "Decided values satisfy the application-specific predicate
validate()." -/
def Validity (s : State P V) : Prop :=
  ∀ p v, M.Correct p → s.decision p = some v → M.validate v

end FastTendermintLean.Spec
