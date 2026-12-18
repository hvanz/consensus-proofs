/-
The types of the Simplex model: the configuration, blocks, blockchains,
messages, quorums, notarizations and finalizations (design, Sections 2.1 to
2.5).

The signatures and the hash function are symbolic. Each message has the name of
its sender, and a block holds its parent chain itself.
-/
import Prelude.Set
import Prelude.Update

namespace SimplexLean

/-! ## Configuration -/

/-- This structure holds the processes, the faulty processes and the leaders
(design, Sections 2.1 and 2.2). The faulty processes are fixed before the run.
`Leader` has no constraint: a property of the schedule is a hypothesis of a
theorem. -/
structure Config (Process : Type) where
  processes : List Process
  processesNodup : processes.Nodup
  faulty : List Process
  faultyNodup : faulty.Nodup
  faultySub : ∀ p ∈ faulty, p ∈ processes
  faultBound : 3 * faulty.length < processes.length
  Leader : Nat → Process

namespace Config

variable {Process : Type}

/-- A process is honest when it is not faulty. -/
def Honest (C : Config Process) (p : Process) : Prop := p ∉ C.faulty

/-- A quorum is a list of distinct processes, with 3|Q| ≥ 2n. This is the
"≥ 2n/3 unique processes" of the paper. -/
def IsQuorum (C : Config Process) (Q : List Process) : Prop :=
  Q.Nodup ∧ (∀ q ∈ Q, q ∈ C.processes) ∧ 2 * C.processes.length ≤ 3 * Q.length

end Config

/-! ## Blocks and blockchains -/

/-- A block is the genesis block b₀, the dummy block ⊥ₕ, or a block of height
`h` with its parent chain and a list of transactions. The parent field holds
the parent chain itself, because the hash function is the identity. -/
inductive Block (Tx : Type) where
  | genesis
  | dummy (h : Nat)
  | block (h : Nat) (parent : List (Block Tx)) (txs : List Tx)

namespace Block

variable {Tx : Type}

/- The `DecidableEq` handler does not apply to a nested inductive type, so the
two functions below decide the equality of blocks and of lists of blocks. -/
mutual

/-- This function decides the equality of two blocks. -/
def decEq [DecidableEq Tx] : (a b : Block Tx) → Decidable (a = b)
  | .genesis, .genesis => isTrue rfl
  | .genesis, .dummy _ => isFalse (by intro e; cases e)
  | .genesis, .block _ _ _ => isFalse (by intro e; cases e)
  | .dummy _, .genesis => isFalse (by intro e; cases e)
  | .dummy h, .dummy h' =>
      if e : h = h' then isTrue (by rw [e])
      else isFalse (by intro e'; injection e' with e''; exact e e'')
  | .dummy _, .block _ _ _ => isFalse (by intro e; cases e)
  | .block _ _ _, .genesis => isFalse (by intro e; cases e)
  | .block _ _ _, .dummy _ => isFalse (by intro e; cases e)
  | .block h p t, .block h' p' t' =>
      match Nat.decEq h h', decEqList p p', (instDecidableEqList t t' : Decidable (t = t')) with
      | isTrue e1, isTrue e2, isTrue e3 => isTrue (by rw [e1, e2, e3])
      | isFalse n, _, _ => isFalse (by intro e; injection e with e1 e2 e3; exact n e1)
      | _, isFalse n, _ => isFalse (by intro e; injection e with e1 e2 e3; exact n e2)
      | _, _, isFalse n => isFalse (by intro e; injection e with e1 e2 e3; exact n e3)

/-- This function decides the equality of two lists of blocks. -/
def decEqList [DecidableEq Tx] : (a b : List (Block Tx)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
  | x :: xs, y :: ys =>
      match decEq x y, decEqList xs ys with
      | isTrue e1, isTrue e2 => isTrue (by rw [e1, e2])
      | isFalse n, _ => isFalse (by intro e; injection e with e1 e2; exact n e1)
      | _, isFalse n => isFalse (by intro e; injection e with e1 e2; exact n e2)

end

instance [DecidableEq Tx] : DecidableEq (Block Tx) := decEq

/-- This function gives the transactions of a block. The genesis block and the
dummy blocks have none. -/
def txs : Block Tx → List Tx
  | .block _ _ t => t
  | _ => []

/-- This function tells if the block can be at position `i` of the chain `c`:
b₀ at position 0, and ⊥ᵢ or a block (i, b₀ … bᵢ₋₁, txs) at position i ≥ 1. -/
def fitsAt [DecidableEq Tx] (c : List (Block Tx)) (i : Nat) : Block Tx → Bool
  | .genesis => i == 0
  | .dummy h => h == i && i != 0
  | .block h parent _ => h == i && i != 0 && parent == c.take i

end Block

variable {Process Tx : Type}

/-- A blockchain is a list b₀, …, bₕ, where b₀ is the genesis block, and each
block bᵢ with 1 ≤ i ≤ h is ⊥ᵢ or a block (i, b₀ … bᵢ₋₁, txs). Its height is
its length minus one. -/
def IsBlockchain [DecidableEq Tx] (c : List (Block Tx)) : Prop :=
  c ≠ [] ∧ ∀ i (hi : i < c.length), (c[i]'hi).fitsAt c i = true

/-- linearize(b₀, …, bₕ) is the concatenation of the transaction lists of the
blocks. -/
def linearize (c : List (Block Tx)) : List Tx := c.flatMap Block.txs

/-! ## Messages -/

/-- This structure is a vote ⟨vote, h, b⟩ with its sender. The block `b` can
be ⊥ₕ. -/
structure Vote (Process Tx : Type) where
  sender : Process
  h : Nat
  block : Block Tx
  deriving DecidableEq

/-- There are four kinds of messages (design, Section 2.4). A proposal and a
forwarded chain hold a set of votes: the votes of the notarizations of the
chain. -/
inductive Message (Process Tx : Type) where
  -- ⟨propose, h, b₀, …, bₕ, S⟩: a proposal for iteration h.
  | propose (sender : Process) (h : Nat) (chain : List (Block Tx))
      (votes : Set (Vote Process Tx))
  -- ⟨vote, h, b⟩: a vote for the block b of height h.
  | vote (v : Vote Process Tx)
  -- ⟨finalize, h⟩: a finalize vote for height h.
  | finalize (sender : Process) (h : Nat)
  -- ⟨notarized, b₀, …, bₕ, S⟩: a notarized blockchain that a process forwards.
  | notarized (sender : Process) (chain : List (Block Tx))
      (votes : Set (Vote Process Tx))

namespace Message

/-- This function gives the sender of a message. The message is signed by its
sender. -/
def sender : Message Process Tx → Process
  | .propose p _ _ _ => p
  | .vote v => v.sender
  | .finalize p _ => p
  | .notarized p _ _ => p

/-- This function gives the votes inside a message: the set S of a proposal or
of a forwarded chain. -/
def inner : Message Process Tx → Set (Vote Process Tx)
  | .propose _ _ _ S => S
  | .notarized _ _ S => S
  | _ => ∅

end Message

/-- This definition adds to a set of messages the votes inside them. A view
holds the votes inside each message that it holds (design, Section 2.5). -/
def expand (M : Set (Message Process Tx)) : Set (Message Process Tx) :=
  {x | x ∈ M ∨ ∃ m, m ∈ M ∧ ∃ v, v ∈ m.inner ∧ x = .vote v}

/-! ## Notarizations and finalizations -/

section Certificates

variable (C : Config Process)

/-- A notarization for the block `b` of height `h` in the set of messages `M`
is a set of votes ⟨vote, h, b⟩ in `M` whose senders are a quorum. -/
def HasNotarization (M : Set (Message Process Tx)) (h : Nat) (b : Block Tx) :
    Prop :=
  ∃ Q, C.IsQuorum Q ∧ ∀ q ∈ Q, Message.vote ⟨q, h, b⟩ ∈ M

/-- A notarization for the block `b` of height `h` in the set of votes `S` of a
message. -/
def HasNotarizationIn (S : Set (Vote Process Tx)) (h : Nat) (b : Block Tx) :
    Prop :=
  ∃ Q, C.IsQuorum Q ∧ ∀ q ∈ Q, (⟨q, h, b⟩ : Vote Process Tx) ∈ S

/-- A notarized blockchain in `M` is a blockchain b₀, …, bₕ such that `M` has a
notarization for each of b₁, …, bₕ. -/
def NotarizedChain [DecidableEq Tx] (M : Set (Message Process Tx))
    (c : List (Block Tx)) : Prop :=
  IsBlockchain c ∧ ∀ i (hi : i < c.length), 1 ≤ i → HasNotarization C M i (c[i]'hi)

/-- A finalization for height `h` in `M` is a set of finalize votes
⟨finalize, h⟩ in `M` whose senders are a quorum. -/
def HasFinalization (M : Set (Message Process Tx)) (h : Nat) : Prop :=
  ∃ Q, C.IsQuorum Q ∧ ∀ q ∈ Q, Message.finalize q h ∈ M

/-- A finalized blockchain in `M` is the genesis block alone, or a notarized
blockchain of height h ≥ 1 such that `M` also has a finalization for h. -/
def FinalizedChain [DecidableEq Tx] (M : Set (Message Process Tx))
    (c : List (Block Tx)) : Prop :=
  c = [.genesis]
  ∨ (NotarizedChain C M c ∧ 2 ≤ c.length ∧ HasFinalization C M (c.length - 1))

/-- The outputs of a view are the linearizations of the finalized blockchains
in it (design, Section 2.5). -/
def Outputs [DecidableEq Tx] (M : Set (Message Process Tx)) : Set (List Tx) :=
  {l | ∃ c, FinalizedChain C M c ∧ l = linearize c}

/-- This definition gives the votes in `M` for the blocks b₁, …, bₕ of the
chain `c`: the set S of a forwarded chain or of a proposal. -/
def votesFor (M : Set (Message Process Tx)) (c : List (Block Tx)) :
    Set (Vote Process Tx) :=
  {v | Message.vote v ∈ M ∧ 1 ≤ v.h ∧ c[v.h]? = some v.block}

/-- A proposal ⟨propose, h, b₀, …, bₕ, S⟩ passes the checks of step 3:
bₕ ≠ ⊥ₕ, b₀, …, bₕ is a blockchain, and S has a notarization for each of
b₁, …, bₕ₋₁. -/
def ProposalPasses [DecidableEq Tx] (h : Nat) (chain : List (Block Tx))
    (S : Set (Vote Process Tx)) : Prop :=
  IsBlockchain chain ∧ chain.length = h + 1 ∧ chain.getLastD .genesis ≠ .dummy h
  ∧ ∀ i (hi : i < chain.length), 1 ≤ i → i < h →
      HasNotarizationIn C S i (chain[i]'hi)

end Certificates

/-- The proposal of L₁ in the initial state: the parent chain b₀ and a block
with no transactions. -/
def initProposal (C : Config Process) : Message Process Tx :=
  .propose (C.Leader 1) 1 [.genesis, .block 1 [.genesis] []] ∅

end SimplexLean
