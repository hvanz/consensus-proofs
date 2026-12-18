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
fields. -/
structure State (Process Tx : Type) where
  -- The current iteration of each process.
  iteration : Process → Nat
  -- This flag tells if the timer of the current iteration fired.
  timerFired : Process → Bool
  -- This flag tells if the process checked a proposal in its current iteration.
  checkedProposal : Process → Bool
  -- The pending transactions of each process, in a fixed order and with no
  -- duplicates. The list never gets smaller.
  pending : Process → List Tx
  -- The view of each process: the messages that it sent or received, and the
  -- votes inside them.
  view : Process → Set (Message Process Tx)
  -- The pool: each message that an honest process sent.
  sent : Set (Message Process Tx)

/-- This definition is the initial state. Each process is in iteration 1, its
two flags are false, and it has no pending transactions. If L₁ is honest, it
multicasts its proposal for iteration 1 in the initial state. -/
def Init (C : Config Process) (s : State Process Tx) : Prop :=
  (∀ p, s.iteration p = 1) ∧ (∀ p, s.timerFired p = false)
  ∧ (∀ p, s.checkedProposal p = false) ∧ (∀ p, s.pending p = [])
  ∧ (∀ p, s.view p = {m | p = C.Leader 1 ∧ C.Honest p ∧ m = initProposal C})
  ∧ s.sent = {m | C.Honest (C.Leader 1) ∧ m = initProposal C}

namespace State

variable [DecidableEq Process]

/-- A multicast by an honest process adds the message to the pool and to the
view of the sender. -/
def multicast (s : State Process Tx) (p : Process) (m : Message Process Tx) :
    State Process Tx :=
  { s with sent := s.sent ∪ {m},
           view := Function.update s.view p (s.view p ∪ expand {m}) }

/-- The process enters the next iteration: its timer of the new iteration
starts, and its two flags become false. -/
def enterNext (s : State Process Tx) (p : Process) : State Process Tx :=
  { s with iteration := Function.update s.iteration p (s.iteration p + 1),
           timerFired := Function.update s.timerFired p false,
           checkedProposal := Function.update s.checkedProposal p false }

end State

/-! ## Actions -/

/-- This type lists the six steps of `Async` (design, Sections 2.6 and 2.7).
Each value that the next state depends on is a parameter, so `effect` is a
function. -/
inductive Action (Process Tx : Type) where
  -- Step 3: the process checks the proposal `m` of the leader of its iteration.
  | checkProposal (p : Process) (m : Message Process Tx)
  -- Step 2, when the timer fires: the process votes for ⊥ₕ.
  | fireTimer (p : Process)
  -- Step 4 for h, then steps 1 and 2 for h+1. The process sees the notarized
  -- blockchain `c`. If it is the leader of h+1, it proposes a block on `c'`.
  | nextIteration (p : Process) (c c' : List (Block Tx))
  -- The process receives each message of the pool that it did not receive.
  | deliver (p : Process)
  -- The faulty process `p` sends the message `m` to the honest process `c` only.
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
  | .deliver p => C.Honest p
  | .faultyStep p _ c => p ∈ C.faulty ∧ C.Honest c
  | .input p _ => C.Honest p

/-! ## Guards

The three guards of the honest steps are separate definitions, because the
guard of `tick` in `PartialSync` reads them. -/

section Guards

variable [DecidableEq Tx] (C : Config Process) (s : State Process Tx)

/-- The guard of step 3: `p` did not check a proposal in its iteration h, and
`m` is a proposal ⟨propose, h, b₀, …, bₕ, S⟩ from Lₕ in the view of `p`. -/
def CheckProposalGuard (p : Process) (m : Message Process Tx) : Prop :=
  s.checkedProposal p = false ∧ m ∈ s.view p
  ∧ ∃ chain S, m = .propose (C.Leader (s.iteration p)) (s.iteration p) chain S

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

/-- A faulty message does not forge: each vote inside it with an honest sender
is in the pool. -/
def NoForgery (m : Message Process Tx) : Prop :=
  ∀ v ∈ m.inner, C.Honest v.sender → Message.vote v ∈ s.sent

end Guards

/-- This function gives the guard of each step. -/
def enabled [DecidableEq Tx] (C : Config Process) :
    Action Process Tx → State Process Tx → Prop
  | .checkProposal p m, s => CheckProposalGuard C s p m
  | .fireTimer p, s => FireTimerGuard s p
  | .nextIteration p c c', s => NextIterationGuard C s p c c'
  | .deliver _, _ => True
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

/-- The effect of step 3. `checkedProposal p` becomes true. If the proposal
passes the checks, `p` multicasts a vote for its last block. -/
noncomputable def checkProposalEffect (s : State Process Tx) (p : Process) :
    Message Process Tx → State Process Tx
  | .propose _ h chain S =>
      let s1 := { s with checkedProposal := Function.update s.checkedProposal p true }
      if ProposalPasses C h chain S then
        s1.multicast p (.vote ⟨p, h, chain.getLastD .genesis⟩)
      else s1
  | _ => { s with checkedProposal := Function.update s.checkedProposal p true }

/-- The effect of step 4 for h, then steps 1 and 2 for h+1, in one step:
1. `p` multicasts ⟨notarized, c, S⟩;
2. if its timer of h did not fire, `p` multicasts ⟨finalize, h⟩;
3. `p` enters h+1, its timer of h+1 starts, and its two flags become false;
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
  | .deliver p, s =>
      { s with view := Function.update s.view p (s.view p ∪ expand s.sent) }
  | .faultyStep _ m c, s =>
      { s with view := Function.update s.view c (s.view c ∪ expand {m}) }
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

end Dynamics

end SimplexLean.Async
