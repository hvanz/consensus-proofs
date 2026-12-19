/-
The transactions of the proposals, and the outputs with a transaction (design,
Section 5.2, items 4 and 6).

The leader of h proposes the block of the pending transactions of its own, on a parent
chain. Thus the blockchain of its proposal has the transaction tx, if tx is pending at
the leader when the leader enters h: tx is in the parent chain, or in the new block. The
run invariant `propTx` states this for each proposal of the pool, for a condition `Q`
on the iteration and on the send time of the proposal. Theorems 3, 4a and 5 use two
conditions.

`confirm_core` is the common end of their proofs. Let an honest leader enter h at a
time e ≥ GST, with `Q h e`. Then Lemma 5b gives, by time e+3δ, a finalized blockchain in
each honest view that is the blockchain of its proposal, so each honest process has an
output with tx.
-/
import Liveness.Lemma5
import Liveness.Lemma6

namespace SimplexLean.Liveness

open PartialSync

variable {Process Tx : Type} [DecidableEq Process] [DecidableEq Tx] {T : Timing}
  {C : Config Process} {ρ : Run Process Tx T C}

/-! ## The new proposal has the pending transactions -/

omit [DecidableEq Process] in
/-- A pending transaction of the leader is in the blockchain of its new proposal. -/
theorem mem_linearize_newProposal (s : Async.State Process Tx) (p : Process)
    (c' : List (Block Tx)) {tx : Tx} (h : tx ∈ s.pending p) :
    tx ∈ linearize (c' ++ [Async.newBlock s p c']) := by
  have hl : linearize (c' ++ [Async.newBlock s p c'])
      = linearize c' ++ (Async.newBlock s p c').txs := by
    simp [linearize, List.flatMap_append]
  rw [hl, List.mem_append]
  by_cases hc : tx ∈ linearize c'
  · exact Or.inl hc
  · refine Or.inr ?_
    simp [Async.newBlock, Block.txs, List.mem_filter, h, hc]

/-- A proposal that a step adds to the pool comes from the step `nextIteration` of its
sender, and it is the new proposal of the sender. -/
theorem new_proposal_cases {s : Async.State Process Tx} {a : Async.Action Process Tx}
    {p : Process} {h : Nat} {chain : List (Block Tx)} {S : Set (Vote Process Tx)}
    (hm : Message.propose p h chain S ∈ (Async.effect C a s).sent)
    (hn : Message.propose p h chain S ∉ s.sent) :
    ∃ c c', a = .nextIteration p c c' ∧ h = s.iteration p + 1
      ∧ chain = c' ++ [Async.newBlock s p c'] := by
  cases a with
  | checkProposal p0 m0 =>
    rw [Async.effect_checkProposal] at hm
    rcases hm with hm | hm
    · exact absurd hm hn
    · obtain ⟨_, _, _, _, _, _, hv⟩ := Async.checkMsgs_cases C hm
      cases hv
  | fireTimer p0 =>
    rw [Async.effect_fireTimer] at hm
    rcases hm with hm | hm
    · exact absurd hm hn
    · have hm' : Message.propose p h chain S ∈ ({Async.timerMsg s p0} : Set (Message Process Tx)) :=
        hm
      rw [Set.mem_singleton_iff] at hm'
      cases hm'
  | nextIteration p0 c c' =>
    rw [Async.effect_nextIteration] at hm
    rcases hm with hm | hm
    · exact absurd hm hn
    · rcases hm with hm | ⟨_, hm⟩ | ⟨_, hm⟩
      · cases hm
      · cases hm
      · unfold Async.newProposal at hm
        injection hm with h1 h2 h3 h4
        subst h1 h2 h3
        exact ⟨c, c', rfl, rfl, rfl⟩
  | deliver p0 => exact absurd hm hn
  | faultyStep p0 m0 c0 => exact absurd hm hn
  | input p0 tx0 => exact absurd hm hn

/-! ## The proposals of a run -/

/-- Run invariant: a proposal of the pool contains the transaction tx, if its iteration
and its send time satisfy `Q`. The hypothesis `hQ` tells that tx is pending at a process
in the state after a step of `nextIteration`, if the new iteration and the clock before
the step satisfy `Q`. -/
theorem propTx {tx : Tx} (Q : Nat → Nat → Prop) (hQ0 : ¬ Q 1 0)
    (hQ : ∀ i p, C.Honest p →
      Q ((ρ (i + 1)).iteration p) (ρ i).now → tx ∈ (ρ (i + 1)).pending p) :
    ∀ i p h chain S, Message.propose p h chain S ∈ (ρ i).sent →
      Q h ((ρ i).sentTime (Message.propose p h chain S)) → tx ∈ linearize chain := by
  intro i
  induction i with
  | zero =>
    intro p h chain S hm hq
    obtain ⟨ha, _, hst, _⟩ := ρ.init
    have hm' : Message.propose p h chain S ∈ (ρ 0).sent := hm
    rw [ha.2.2.2.2.2.1] at hm'
    obtain ⟨_, hmi⟩ := hm'
    unfold initProposal at hmi
    injection hmi with h1 h2 h3 h4
    have hst0 := hst _ hm
    rw [hst0, h2] at hq
    exact absurd hq hQ0
  | succ i ih =>
    intro p h chain S hm hq
    rcases ρ.step_cases i with ⟨a, hl, he, ht, hs⟩ | ⟨_, hs⟩
    · by_cases hmem : Message.propose p h chain S ∈ (ρ i).sent
      · rw [(ρ.mono_succ i).sentTime_eq _ hmem] at hq
        exact ih p h chain S hmem hq
      · have hts : (ρ (i + 1)).toState = Async.effect C a (ρ i).toState := by
          rw [hs]
          exact Refinement.PartialSyncToAsync.effect_step T C (ρ i) a
        have hm_eff : Message.propose p h chain S ∈ (Async.effect C a (ρ i).toState).sent := by
          rw [← hts]
          exact hm
        obtain ⟨c, c', rfl, hh, hchain⟩ := new_proposal_cases hm_eff hmem
        have hp : C.Honest p := hl
        have hst : (ρ (i + 1)).sentTime = stamp (ρ i) := by
          rw [hs]
          rfl
        have hit : (ρ (i + 1)).iteration p = (ρ i).iteration p + 1 := by
          rw [hts, Async.effect_nextIteration]
          simp
        have hpend : (ρ (i + 1)).pending p = (ρ i).pending p := by
          rw [hts, Async.effect_nextIteration]
        rw [hst] at hq
        unfold stamp at hq
        simp only [hmem, ite_false] at hq
        rw [hh, ← hit] at hq
        have := hQ i p hp hq
        rw [hpend] at this
        rw [hchain]
        exact mem_linearize_newProposal (ρ i).toState p c' this
    · have h1 : (ρ (i + 1)).sent = (ρ i).sent := by
        rw [hs]
        rfl
      have h2 : (ρ (i + 1)).sentTime = (ρ i).sentTime := by
        rw [hs]
        rfl
      rw [h1] at hm
      rw [h2] at hq
      exact ih p h chain S hm hq

/-! ## The output with a transaction -/

/-- Let an honest leader enter h at a time e ≥ GST, with `Q h e`, and let e ≤ e′ + δ for
each entry e′ of an honest process into h. Then by time e+3δ, each honest process has an
output that contains tx. -/
theorem confirm_core {tx : Tx} {h e : Nat} (Q : Nat → Nat → Prop) (hQ0 : ¬ Q 1 0)
    (hQ : ∀ i p, C.Honest p →
      Q ((ρ (i + 1)).iteration p) (ρ i).now → tx ∈ (ρ (i + 1)).pending p)
    (hL : C.Honest (C.Leader h)) (hgst : T.gst ≤ e)
    (hent : ∃ i, (ρ i).enteredAt (C.Leader h) h = some e) (hQe : Q h e)
    (hearly : ∀ i q e', C.Honest q → (ρ i).enteredAt q h = some e' → e ≤ e' + T.delta) :
    ρ.By (e + 3 * T.delta)
      (fun s => ∀ q, C.Honest q → ∃ l ∈ Outputs C (s.view q), tx ∈ l) := by
  intro i hi
  obtain ⟨chain, S, hmem, hst, hf⟩ := lemma5b_by hL hgst hent hearly i hi
  have htx := propTx Q hQ0 hQ i _ h chain S hmem (by rw [hst]; exact hQe)
  intro q hq
  exact ⟨linearize chain, ⟨chain, (hf q hq).1, rfl⟩, htx⟩

end SimplexLean.Liveness
