/-
The `Async` level of the Simplex model: no clock, a timer can fire at any time,
and a delivery has no deadline (design, Sections 2.6 to 2.8).

The step names are those of the design (Section 7.2). The numbers of the steps
are those of Figure 1 of the paper.
-/
import Core.Types

namespace SimplexLean.Async

open Classical

variable {Process Tx : Type}

/-! ## State -/

/-- This structure is the global state. The first five fields are the local
state of each honest process. `sent` is the pool: each message that an honest
process sent. A faulty process has no local state, and no step reads its
fields. `forged` is a ghost flag, and no guard reads it. -/
structure State (Process Tx : Type) where
  -- The current iteration of each process.
  iteration : Process → Nat
  -- This flag tells if the timer of the current iteration fired.
  timerFired : Process → Bool
  -- This flag tells if the process checked a proposal of the iteration h. The
  -- flag of h stays true after the process leaves h.
  checkedProposal : Process → Nat → Bool
  -- The pending transactions of each process, in a fixed order and with no
  -- duplicates. The list never gets smaller.
  pending : Process → List Tx
  -- The view of each process: the messages that it sent or received, and the
  -- votes inside them.
  view : Process → Set (Message Process Tx)
  -- The pool: each message that an honest process sent.
  sent : Set (Message Process Tx)
  -- This flag tells if a faulty process sent a message that forges a vote of
  -- an honest process.
  forged : Bool

/-- This definition is the initial state. Each process is in iteration 1, its
flags are false, and it has no pending transactions. If L₁ is honest, it
multicasts its proposal for iteration 1 in the initial state. Each view is
empty, and no forgery occurred. -/
def Init (C : Config Process) (s : State Process Tx) : Prop :=
  (∀ p, s.iteration p = 1) ∧ (∀ p, s.timerFired p = false)
  ∧ (∀ p h, s.checkedProposal p h = false) ∧ (∀ p, s.pending p = [])
  ∧ (∀ p, s.view p = ∅)
  ∧ s.sent = {m | C.Honest (C.Leader 1) ∧ m = initProposal C}
  ∧ s.forged = false

namespace State

variable [DecidableEq Process]

/-- A multicast by an honest process adds the message to the pool. The sender
also gets its own copy by a `deliver` step, as each other process does. -/
def multicast (s : State Process Tx) (_p : Process) (m : Message Process Tx) :
    State Process Tx :=
  { s with sent := s.sent ∪ {m} }

/-- The process enters the next iteration: its timer of the new iteration
starts, and its flag `timerFired` becomes false. -/
def enterNext (s : State Process Tx) (p : Process) : State Process Tx :=
  { s with iteration := Function.update s.iteration p (s.iteration p + 1),
           timerFired := Function.update s.timerFired p false }

end State

/-! ## Actions -/

/-- This type lists the six steps of `Async` (design, Sections 2.6 and 2.7).
Each value that the next state depends on is a parameter, so `effect` is a
function. -/
inductive Action (Process Tx : Type) where
  -- Step 3: the process checks the proposal `m` of the leader of the iteration h,
  -- where h is the iteration of the process or an earlier iteration.
  | checkProposal (p : Process) (m : Message Process Tx)
  -- Step 2, when the timer fires: the process votes for ⊥ₕ.
  | fireTimer (p : Process)
  -- Step 4 for h, then steps 1 and 2 for h+1. The process sees the notarized
  -- blockchain `c`. If it is the leader of h+1, it proposes a block on `c'`.
  | nextIteration (p : Process) (c c' : List (Block Tx))
  -- The process receives the messages of `M`. The guard makes sure that `M` is a
  -- part of the pool. The adversary picks `M`, so it can deliver each message
  -- at any time and in any order.
  | deliver (p : Process) (M : Set (Message Process Tx))
  -- The faulty process `p` sends the message `m` to the honest process `c` only.
  -- The message can have another sender, so it can forge.
  | faultyStep (p : Process) (m : Message Process Tx) (c : Process)
  -- The environment adds the transaction `tx` to the pending transactions of
  -- the process.
  | input (p : Process) (tx : Tx)

/-- A step is legal when an honest process takes it, or when a faulty process
sends to an honest process. -/
def legal (C : Config Process) : Action Process Tx → Prop
  | .checkProposal p _ => C.Honest p
  | .fireTimer p => C.Honest p
  | .nextIteration p _ _ => C.Honest p
  | .deliver p _ => C.Honest p
  | .faultyStep p _ c => p ∈ C.faulty ∧ C.Honest c
  | .input p _ => C.Honest p

/-! ## Guards

The three guards of the honest steps are separate definitions, because the
guard of `tick` in `PartialSync` reads them. -/

section Guards

variable [DecidableEq Tx] (C : Config Process) (s : State Process Tx)

/-- The guard of step 3: `m` is a proposal ⟨propose, h, b₀, …, bₕ, S⟩ from Lₕ
in the view of `p`, h is not larger than the iteration of `p`, and `p` did not
check a proposal of h. Thus `p` can vote for a proposal that comes late, after
it left h. -/
def CheckProposalGuard (p : Process) (m : Message Process Tx) : Prop :=
  m ∈ s.view p ∧ ∃ h chain S, 1 ≤ h ∧ h ≤ s.iteration p
    ∧ s.checkedProposal p h = false ∧ m = .propose (C.Leader h) h chain S

/-- The guard of step 2 in `Async`: the timer of the iteration of `p` did not
fire. -/
def FireTimerGuard (p : Process) : Prop := s.timerFired p = false

/-- The guard of step 4: `c` is a notarized blockchain of height h in the view
of `p`, where h is the iteration of `p`. If `p` is Lₕ₊₁, `c'` is also a
notarized blockchain of height h in its view. -/
def NextIterationGuard (p : Process) (c c' : List (Block Tx)) : Prop :=
  NotarizedChain C (s.view p) c ∧ c.length = s.iteration p + 1
  ∧ (p = C.Leader (s.iteration p + 1) →
      NotarizedChain C (s.view p) c' ∧ c'.length = s.iteration p + 1)

/-- A faulty message does not forge a vote: each vote inside it with an honest
sender is in the pool. -/
def NoForgery (m : Message Process Tx) : Prop :=
  ∀ v ∈ m.inner, C.Honest v.sender → Message.vote v ∈ s.sent

/-- A message of a faulty process forges when it has an honest sender and is not
in the pool, or when it forges a vote inside it. Such a step sets the flag
`forged`. A message of the pool, or a message of a faulty sender with no forged
vote, does not forge. -/
def Forges (m : Message Process Tx) : Prop :=
  (C.Honest m.sender ∧ m ∉ s.sent) ∨ ¬ NoForgery C s m

end Guards

/-- This function gives the guard of each step. A faulty process can send each
message, also a message that forges the name of an honest process. -/
def enabled [DecidableEq Tx] (C : Config Process) :
    Action Process Tx → State Process Tx → Prop
  | .checkProposal p m, s => CheckProposalGuard C s p m
  | .fireTimer p, s => FireTimerGuard s p
  | .nextIteration p c c', s => NextIterationGuard C s p c c'
  | .deliver _ M, s => M ⊆ s.sent
  | .faultyStep _ _ _, _ => True
  | .input _ _, _ => True

/-- This function gives the guard of each step with no forgery ("NF"). A faulty
process sends only a message with its own name, and with no forged vote. The
proofs use this guard, and `Reachable.toNF` connects it to `enabled`. -/
def enabledNF [DecidableEq Tx] (C : Config Process) :
    Action Process Tx → State Process Tx → Prop
  | .checkProposal p m, s => CheckProposalGuard C s p m
  | .fireTimer p, s => FireTimerGuard s p
  | .nextIteration p c c', s => NextIterationGuard C s p c c'
  | .deliver _ M, s => M ⊆ s.sent
  | .faultyStep p m _, s => m.sender = p ∧ NoForgery C s m
  | .input _ _, _ => True

/-! ## Effects -/

section Effects

variable [DecidableEq Process] [DecidableEq Tx] (C : Config Process)

/-- The new block of the leader `p` for iteration h+1 on the parent chain `c'`:
each pending transaction of `p` that is not in `c'`, in the order of the
pending list. -/
def newBlock (s : State Process Tx) (p : Process) (c' : List (Block Tx)) :
    Block Tx :=
  .block (s.iteration p + 1) c' ((s.pending p).filter (fun tx => tx ∉ linearize c'))

/-- The proposal of the leader `p` for iteration h+1 on the parent chain `c'`.
Its set S holds the votes in the view of `p` for the blocks of `c'`. -/
def newProposal (s : State Process Tx) (p : Process) (c' : List (Block Tx)) :
    Message Process Tx :=
  .propose p (s.iteration p + 1) (c' ++ [newBlock s p c']) (votesFor (s.view p) c')

/-- The flags `checkedProposal` after `p` checks the message: the flag of `p`
for the iteration of a proposal becomes true. Another message changes no flag. -/
def checkFlags (s : State Process Tx) (p : Process) :
    Message Process Tx → Process → Nat → Bool
  | .propose _ h _ _ =>
      Function.update s.checkedProposal p (Function.update (s.checkedProposal p) h true)
  | _ => s.checkedProposal

/-- The effect of step 3. The flag `checkedProposal` of `p` for the iteration of
the proposal becomes true. If the proposal passes the checks, `p` multicasts a
vote for its last block. -/
noncomputable def checkProposalEffect (s : State Process Tx) (p : Process)
    (m : Message Process Tx) : State Process Tx :=
  match m with
  | .propose _ h chain S =>
      let s1 := { s with checkedProposal := checkFlags s p m }
      if ProposalPasses C h chain S then
        s1.multicast p (.vote ⟨p, h, chain.getLastD .genesis⟩)
      else s1
  | _ => s

/-- The effect of step 4 for h, then steps 1 and 2 for h+1, in one step:
1. `p` multicasts ⟨notarized, c, S⟩;
2. if its timer of h did not fire, `p` multicasts ⟨finalize, h⟩;
3. `p` enters h+1, its timer of h+1 starts, and its flag `timerFired` becomes
   false;
4. if `p` is Lₕ₊₁, it multicasts a proposal for h+1 with the parent chain `c'`.
-/
def nextIterationEffect (s : State Process Tx) (p : Process)
    (c c' : List (Block Tx)) : State Process Tx :=
  let h := s.iteration p
  let s1 := s.multicast p (.notarized p c (votesFor (s.view p) c))
  let s2 := if s.timerFired p then s1 else s1.multicast p (.finalize p h)
  let s3 := s2.enterNext p
  if p = C.Leader (h + 1) then s3.multicast p (newProposal s p c') else s3

/-- This function gives the effect of each step. -/
noncomputable def effect : Action Process Tx → State Process Tx → State Process Tx
  | .checkProposal p m, s => checkProposalEffect C s p m
  | .fireTimer p, s =>
      let s1 := { s with timerFired := Function.update s.timerFired p true }
      s1.multicast p (.vote ⟨p, s.iteration p, .dummy (s.iteration p)⟩)
  | .nextIteration p c c', s => nextIterationEffect C s p c c'
  | .deliver p M, s =>
      { s with view := Function.update s.view p (s.view p ∪ expand M) }
  | .faultyStep _ m c, s =>
      { s with view := Function.update s.view c (s.view c ∪ expand {m}),
               forged := if Forges C s m then true else s.forged }
  | .input p tx, s =>
      let l := if tx ∈ s.pending p then s.pending p else s.pending p ++ [tx]
      { s with pending := Function.update s.pending p l }

end Effects

/-! ## Runs -/

section Dynamics

variable [DecidableEq Process] [DecidableEq Tx] (C : Config Process)

/-- This definition is the next-state relation: a legal, enabled step takes
`s` to `s'`. -/
def Next (s s' : State Process Tx) : Prop :=
  ∃ a, legal C a ∧ enabled C a s ∧ s' = effect C a s

/-- This type gives the reachable states: each initial state, and each state
that a legal, enabled step reaches from a reachable state. -/
inductive Reachable : State Process Tx → Prop where
  | init {s : State Process Tx} (h : Init C s) : Reachable s
  | step {s : State Process Tx} {a : Action Process Tx}
      (hs : Reachable s) (hl : legal C a) (he : enabled C a s) :
      Reachable (effect C a s)

/-- This definition is the next-state relation with no forgery. -/
def NextNF (s s' : State Process Tx) : Prop :=
  ∃ a, legal C a ∧ enabledNF C a s ∧ s' = effect C a s

/-- This type gives the states that the steps with no forgery reach. -/
inductive ReachableNF : State Process Tx → Prop where
  | init {s : State Process Tx} (h : Init C s) : ReachableNF s
  | step {s : State Process Tx} {a : Action Process Tx}
      (hs : ReachableNF s) (hl : legal C a) (he : enabledNF C a s) :
      ReachableNF (effect C a s)

/-- A step other than `faultyStep` does not change the flag `forged`. -/
theorem forged_effect_of_ne {a : Action Process Tx} {s : State Process Tx}
    (ha : ∀ p m c, a ≠ .faultyStep p m c) : (effect C a s).forged = s.forged := by
  cases a with
  | checkProposal p m =>
    cases m <;> simp only [effect, checkProposalEffect] <;> (try split) <;> rfl
  | nextIteration p c c' =>
    simp only [effect, nextIterationEffect]
    repeat (first | rfl | split)
  | faultyStep p m c => exact absurd rfl (ha p m c)
  | _ => rfl

/-- The flag `forged` never becomes false again, and a `faultyStep` that keeps it
false sends a message that does not forge. -/
theorem forged_false_of_effect {a : Action Process Tx} {s : State Process Tx}
    (hf : (effect C a s).forged = false) :
    s.forged = false ∧ ∀ p m c, a = .faultyStep p m c → ¬ Forges C s m := by
  by_cases ha : ∃ p m c, a = .faultyStep p m c
  · obtain ⟨p, m, c, rfl⟩ := ha
    by_cases hn : Forges C s m
    · simp only [effect, hn, ↓reduceIte] at hf
      exact absurd hf Bool.noConfusion
    · simp only [effect, hn, ↓reduceIte] at hf
      exact ⟨hf, fun _ _ _ e => by cases e; exact hn⟩
  · have ha' : ∀ p m c, a ≠ .faultyStep p m c := fun p m c e => ha ⟨p, m, c, e⟩
    rw [forged_effect_of_ne C ha'] at hf
    exact ⟨hf, fun p m c e => absurd e (ha' p m c)⟩

/-- A step of the model whose next state has no forgery has the effect of a step
with no forgery. This step is the same step, or for a `faultyStep` with the
message m to c, one of these steps:
* `deliver c {m}`, when the sender of m is honest, so m is in the pool;
* the `faultyStep` of the sender of m, when this sender is faulty. -/
theorem stepNF_of_step {a : Action Process Tx} {s : State Process Tx}
    (hl : legal C a) (he : enabled C a s) (hf : (effect C a s).forged = false) :
    s.forged = false ∧ ∃ a', legal C a' ∧ enabledNF C a' s ∧ effect C a' s = effect C a s
      ∧ (a' = a ∨ ∃ p m c, a = .faultyStep p m c
          ∧ (a' = .deliver c {m} ∨ a' = .faultyStep m.sender m c)) := by
  obtain ⟨hf0, hnf⟩ := forged_false_of_effect C hf
  refine ⟨hf0, ?_⟩
  cases a with
  | faultyStep p m c =>
    have hn := hnf p m c rfl
    have hnof : NoForgery C s m := Classical.byContradiction fun h => hn (Or.inr h)
    have heff : effect C (.faultyStep p m c) s
        = { s with view := Function.update s.view c (s.view c ∪ expand {m}) } := by
      show { s with view := _, forged := if Forges C s m then true else s.forged } = _
      simp only [hn, ↓reduceIte]
    by_cases hs : C.Honest m.sender
    · have hm : m ∈ s.sent := Classical.byContradiction fun h => hn (Or.inl ⟨hs, h⟩)
      refine ⟨.deliver c {m}, hl.2, fun x hx => ?_, by rw [heff]; rfl,
        Or.inr ⟨p, m, c, rfl, Or.inl rfl⟩⟩
      rw [Set.mem_singleton_iff.1 hx]
      exact hm
    · exact ⟨.faultyStep m.sender m c, ⟨Classical.not_not.1 hs, hl.2⟩, ⟨rfl, hnof⟩, rfl,
        Or.inr ⟨p, m, c, rfl, Or.inr rfl⟩⟩
  | _ => exact ⟨_, hl, he, rfl, Or.inl rfl⟩

omit [DecidableEq Process] in
/-- The guard with no forgery implies the guard of the model. -/
theorem enabled_of_enabledNF {a : Action Process Tx} {s : State Process Tx}
    (he : enabledNF C a s) : enabled C a s := by
  cases a with
  | faultyStep p m c => trivial
  | _ => exact he

/-- A legal step with no forgery does not change the flag `forged`. -/
theorem forged_effect_of_enabledNF {a : Action Process Tx} {s : State Process Tx}
    (hl : legal C a) (he : enabledNF C a s) : (effect C a s).forged = s.forged := by
  cases a with
  | faultyStep p m c =>
    have hn : ¬ Forges C s m := by
      rintro (⟨hh, -⟩ | hn)
      · exact hh (he.1 ▸ hl.1)
      · exact hn he.2
    show (if Forges C s m then true else s.forged) = s.forged
    simp only [hn, ↓reduceIte]
  | _ => exact forged_effect_of_ne C (fun _ _ _ e => by cases e)

/-- A state that the steps with no forgery reach is reachable, and no forgery
occurred in it. -/
theorem ReachableNF.toReachable {s : State Process Tx} (hr : ReachableNF C s) :
    Reachable C s ∧ s.forged = false := by
  induction hr with
  | init h => exact ⟨.init h, h.2.2.2.2.2.2⟩
  | step _ hl he ih =>
    exact ⟨.step ih.1 hl (enabled_of_enabledNF C he),
      (forged_effect_of_enabledNF C hl he).trans ih.2⟩

/-- A reachable state in which no forgery occurred is reachable by the steps with
no forgery. -/
theorem Reachable.toNF {s : State Process Tx} (hr : Reachable C s)
    (hf : s.forged = false) : ReachableNF C s := by
  induction hr with
  | init h => exact .init h
  | @step s a _ hl he ih =>
    obtain ⟨hf0, a', hl', he', heq, -⟩ := stepNF_of_step C hl he hf
    rw [← heq]
    exact .step (ih hf0) hl' he'

end Dynamics

end SimplexLean.Async
