/-
Theorem 2, consistency (design, Sections 4.1 and 5.1, item 6): an output of an
honest process p and an output of an honest process q are prefixes one of the
other.

Let c and c′ be finalized blockchains of heights h ≤ h′, in the views of p and
q. If h = 0, then c is the genesis block alone, and its output is empty. If
h ≥ 1, Lemma 3 shows that bₕ and b′ₕ are not ⊥ₕ, and Lemma 2 then shows that
bₕ = b′ₕ. The parent field of bₕ shows that c is a prefix of c′.
-/
import Safety.Notarization

namespace SimplexLean

variable {Process Tx : Type} [DecidableEq Tx]

/-! ## Blockchains with the same block at a height -/

/-- Let two blockchains have the same block at the height h ≥ 1, and let this
block be not ⊥ₕ. Then the two blockchains have the same blocks below h. The block
holds its parent chain. -/
theorem chain_take_eq {c c' : List (Block Tx)} (hc : IsBlockchain c)
    (hc' : IsBlockchain c') {h : Nat} (h1 : 1 ≤ h) (hlt : h < c.length)
    (hlt' : h < c'.length) (heq : c[h]'hlt = c'[h]'hlt')
    (hnd : c[h]'hlt ≠ .dummy h) : c.take h = c'.take h := by
  have f := hc.2 h hlt
  have f' := hc'.2 h hlt'
  rw [← heq] at f'
  generalize c[h]'hlt = b at f f' hnd
  cases b with
  | genesis =>
    simp [Block.fitsAt] at f
    omega
  | dummy k =>
    simp [Block.fitsAt] at f
    exact absurd (by rw [f.1]) hnd
  | block k parent txs =>
    simp [Block.fitsAt] at f f'
    exact f.2.symm.trans f'.2

/-- Let two blockchains have the same block at the height h ≥ 1, let this block be
not ⊥ₕ, and let the first blockchain have the height h. If the second blockchain
is not shorter, then the first one is a prefix of the second one. -/
theorem chain_prefix {c c' : List (Block Tx)} (hc : IsBlockchain c)
    (hc' : IsBlockchain c') {h : Nat} (h1 : 1 ≤ h) (hlen : h + 1 = c.length)
    (hlt' : h < c'.length) (heq : c[h]'(by omega) = c'[h]'hlt')
    (hnd : c[h]'(by omega) ≠ .dummy h) : c <+: c' := by
  have hlt : h < c.length := by omega
  have ht := chain_take_eq hc hc' h1 hlt hlt' heq hnd
  have e1 : c.take (h + 1) = c := List.take_of_length_le (by omega)
  have e2 := List.take_succ_eq_append_getElem hlt
  have e3 := List.take_succ_eq_append_getElem hlt'
  have e4 : c = c'.take (h + 1) := by
    rw [← e1, e2, e3, ht]
    simp only [heq]
  rw [e4]
  exact List.take_prefix _ _

omit [DecidableEq Tx] in
/-- The outputs of two chains of which one is a prefix of the other. -/
theorem linearize_prefix {c c' : List (Block Tx)} (h : c <+: c') :
    linearize c <+: linearize c' := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨linearize t, by simp [linearize, List.flatMap_append]⟩

namespace Async

variable [DecidableEq Process] {C : Config Process} {s : State Process Tx}

/-- Let c be a finalized blockchain of height h ≥ 1 in the view of the honest
process p, and let c′ be a notarized blockchain of height h or more in the view of
the honest process q. Then c is a prefix of c′. -/
theorem finalized_prefix (hr : ReachableNF C s) {p q : Process} (hp : C.Honest p)
    (hq : C.Honest q) {c c' : List (Block Tx)}
    (hc : NotarizedChain C (s.view p) c) (h2 : 2 ≤ c.length)
    (hfin : HasFinalization C (s.view p) (c.length - 1))
    (hc' : NotarizedChain C (s.view q) c') (hle : c.length ≤ c'.length) :
    c <+: c' := by
  have hlt : c.length - 1 < c.length := by omega
  have hlt' : c.length - 1 < c'.length := by omega
  have h1 : 1 ≤ c.length - 1 := by omega
  -- Both blocks at the height h have a notarization in the honest view.
  have n1 : HasNotarization C (honestView C s) (c.length - 1) (c[c.length - 1]'hlt) :=
    (hc.2 _ hlt h1).mono (view_subset_honestView hp)
  have n2 : HasNotarization C (honestView C s) (c.length - 1) (c'[c.length - 1]'hlt') :=
    (hc'.2 _ hlt' h1).mono (view_subset_honestView hq)
  -- Lemma 3: neither block is the dummy block.
  have hf := hfin.mono (view_subset_honestView hp)
  have l3 := lemma3_noDummyNotarizationNF hr hf
  have hnd : c[c.length - 1]'hlt ≠ .dummy (c.length - 1) := fun e => l3 (e ▸ n1)
  have hnd' : c'[c.length - 1]'hlt' ≠ .dummy (c.length - 1) := fun e => l3 (e ▸ n2)
  -- Lemma 2: the two blocks are equal.
  have heq : c[c.length - 1]'hlt = c'[c.length - 1]'hlt' := by
    refine Classical.byContradiction fun hne => ?_
    exact lemma2_notarizedUniqueNF hr _ hne hnd hnd' ⟨n1, n2⟩
  exact chain_prefix hc.1 hc'.1 h1 (by omega) hlt' heq hnd

/-- Theorem 2, consistency: let LOG be an output of the honest process p, and let
LOG′ be an output of the honest process q. Then LOG is a prefix of LOG′, or LOG′ is
a prefix of LOG. -/
theorem theorem2_consistencyNF (hr : ReachableNF C s) {p q : Process} (hp : C.Honest p)
    (hq : C.Honest q) {l l' : List Tx} (hl : l ∈ Outputs C (s.view p))
    (hl' : l' ∈ Outputs C (s.view q)) : l <+: l' ∨ l' <+: l := by
  obtain ⟨c, hc, rfl⟩ := hl
  obtain ⟨c', hc', rfl⟩ := hl'
  rcases hc with rfl | ⟨hn, h2, hf⟩
  · exact Or.inl (by simp [linearize, Block.txs])
  rcases hc' with rfl | ⟨hn', h2', hf'⟩
  · exact Or.inr (by simp [linearize, Block.txs])
  rcases Nat.le_total c.length c'.length with hle | hle
  · exact Or.inl (linearize_prefix (finalized_prefix hr hp hq hn h2 hf hn' hle))
  · exact Or.inr (linearize_prefix (finalized_prefix hr hq hp hn' h2' hf' hn hle))

/-- Theorem 2, consistency, for each reachable state of the model in which no
forgery occurred: let LOG be an output of the honest process p, and let LOG′ be an
output of the honest process q. Then LOG is a prefix of LOG′, or LOG′ is a prefix
of LOG. -/
theorem theorem2_consistency (hr : Reachable C s) (hnf : s.forged = false)
    {p q : Process} (hp : C.Honest p) (hq : C.Honest q) {l l' : List Tx}
    (hl : l ∈ Outputs C (s.view p)) (hl' : l' ∈ Outputs C (s.view q)) :
    l <+: l' ∨ l' <+: l :=
  theorem2_consistencyNF (Reachable.toNF C hr hnf) hp hq hl hl'

end Async

end SimplexLean
