/-
Facts about blockchains and quorums for the liveness proofs (design, Section 5.2).

The proofs of Lemmas 4 to 6 build a notarized blockchain from a part of another
one, from a notarization for a dummy block, or from the proposal of a leader.
They also compare two blockchains with the same last block. This module gives
these facts, which hold for each set of messages. It has no state and no run.
-/
import Safety.Notarization

namespace SimplexLean

variable {Process Tx : Type} [DecidableEq Tx]

/-! ## Blockchains -/

/-- A block fits at the position `i` of two chains in the same way, if the two
chains have the same first `i` blocks. -/
theorem fitsAt_congr {c c' : List (Block Tx)} {i : Nat} (h : c.take i = c'.take i)
    (b : Block Tx) : b.fitsAt c i = b.fitsAt c' i := by
  cases b <;> simp [Block.fitsAt, h]

/-- The first `k` blocks of a blockchain are a blockchain, for 1 ≤ k. -/
theorem IsBlockchain.take {c : List (Block Tx)} (hc : IsBlockchain c) {k : Nat}
    (h1 : 1 ≤ k) (hk : k ≤ c.length) : IsBlockchain (c.take k) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := List.length_take_of_le hk
    rw [h] at this
    simp at this
    omega
  · intro i hi
    have hi' : i < k := by
      have := List.length_take_of_le hk
      omega
    have e1 : (c.take k)[i]'hi = c[i]'(by omega) := List.getElem_take ..
    rw [e1]
    have := hc.2 i (by omega)
    rw [← this]
    apply fitsAt_congr
    rw [List.take_take]
    congr 1
    omega

omit [DecidableEq Tx] in
/-- The last block of a nonempty list is its block at the last position. -/
theorem getLastD_eq_getElem {c : List (Block Tx)} (h : c ≠ []) (d : Block Tx) :
    c.getLastD d = c[c.length - 1]'(by
      have := List.length_pos_iff.2 h
      omega) := by
  have hl : c.length - 1 < c.length := by
    have := List.length_pos_iff.2 h
    omega
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl]
  rfl

omit [DecidableEq Tx] in
/-- A list with k+1 blocks is its first k blocks and the block at position k. -/
theorem chain_split {c : List (Block Tx)} {k : Nat} (hl : c.length = k + 1) :
    c = c.take k ++ [c[k]'(by omega)] := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    have hlen : (c.take k).length = k := List.length_take_of_le (by omega)
    by_cases hik : i < k
    · rw [List.getElem_append_left (by omega)]
      exact (List.getElem_take ..).symm
    · have hik' : i = k := by
        have : i < (c.take k ++ [c[k]'(by omega)]).length := h2
        simp at this
        omega
      subst hik'
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

/-- A blockchain with the dummy block ⊥ₕ added at the position h = length. -/
theorem IsBlockchain.append_dummy {c : List (Block Tx)} (hc : IsBlockchain c) :
    IsBlockchain (c ++ [.dummy c.length]) := by
  have hpos : c.length ≠ 0 := by
    have := List.length_pos_iff.2 hc.1
    omega
  refine ⟨by simp, ?_⟩
  intro i hi
  by_cases hik : i < c.length
  · rw [List.getElem_append_left hik]
    have := hc.2 i hik
    rw [← this]
    apply fitsAt_congr
    rw [List.take_append_of_le_length (by omega)]
  · have hi' : i = c.length := by
      simp at hi
      omega
    subst hi'
    rw [List.getElem_append_right (by omega)]
    simp [Block.fitsAt, hpos]

/-- A blockchain with a block of height h = length added at the position h. The
parent field of the block is the blockchain. -/
theorem IsBlockchain.append_block {c : List (Block Tx)} (hc : IsBlockchain c)
    (txs : List Tx) : IsBlockchain (c ++ [.block c.length c txs]) := by
  have hpos : c.length ≠ 0 := by
    have := List.length_pos_iff.2 hc.1
    omega
  refine ⟨by simp, ?_⟩
  intro i hi
  by_cases hik : i < c.length
  · rw [List.getElem_append_left hik]
    have := hc.2 i hik
    rw [← this]
    apply fitsAt_congr
    rw [List.take_append_of_le_length (by omega)]
  · have hi' : i = c.length := by
      simp at hi
      omega
    subst hi'
    rw [List.getElem_append_right (by omega)]
    simp [Block.fitsAt, hpos]

/-- Two blockchains with the same length and the same last block are equal, if
the last block has a parent chain. -/
theorem chain_eq_of_last {c1 c2 : List (Block Tx)} (h1 : IsBlockchain c1)
    (h2 : IsBlockchain c2) (hl : c1.length = c2.length) (hpos : 2 ≤ c1.length)
    (hb : c1.getLastD .genesis = c2.getLastD .genesis)
    (hblk : ∃ n parent txs, c1.getLastD .genesis = .block n parent txs) :
    c1 = c2 := by
  obtain ⟨n, parent, txs, hbl⟩ := hblk
  obtain ⟨k, hk⟩ : ∃ k, c1.length = k + 1 := ⟨c1.length - 1, by omega⟩
  have hk2 : c2.length = k + 1 := by omega
  have hne1 : c1 ≠ [] := h1.1
  have hne2 : c2 ≠ [] := h2.1
  have e1 := getLastD_eq_getElem hne1 .genesis
  have e2 := getLastD_eq_getElem hne2 .genesis
  have hkk : c1.length - 1 = k := by omega
  have hkk2 : c2.length - 1 = k := by omega
  have l1 : c1[k]'(by omega) = .block n parent txs := by
    rw [← hbl, e1]
    congr 1
    omega
  have l2 : c2[k]'(by omega) = .block n parent txs := by
    rw [← hbl, hb, e2]
    congr 1
    omega
  have f1 := h1.2 k (by omega)
  have f2 := h2.2 k (by omega)
  rw [l1] at f1
  rw [l2] at f2
  simp [Block.fitsAt] at f1 f2
  have t1 : parent = c1.take k := f1.2
  have t2 : parent = c2.take k := f2.2
  rw [chain_split hk, chain_split hk2, l1, l2, ← t1, ← t2]

omit [DecidableEq Tx] in
/-- The last block of a list with k+1 blocks is its block at the position k. -/
theorem getLastD_eq_getElem_of_length {c : List (Block Tx)} {k : Nat} (hl : c.length = k + 1)
    (d : Block Tx) : c.getLastD d = c[k]'(by omega) := by
  have hne : c ≠ [] := by
    intro h
    subst h
    simp at hl
  rw [getLastD_eq_getElem hne d]
  congr 1
  omega

/-- The last block of a blockchain with k+1 blocks and k ≥ 1 is a block with
parent chain, if it is not ⊥ₖ. -/
theorem last_is_block {c : List (Block Tx)} {k : Nat} (hc : IsBlockchain c)
    (hl : c.length = k + 1) (hk : 1 ≤ k) (hd : c.getLastD .genesis ≠ .dummy k) :
    ∃ n parent txs, c.getLastD .genesis = .block n parent txs := by
  have hf := hc.2 k (by omega)
  rw [← getLastD_eq_getElem_of_length hl] at hf
  generalize c.getLastD .genesis = b at hf hd ⊢
  cases b with
  | genesis =>
    simp [Block.fitsAt] at hf
    omega
  | dummy n =>
    simp [Block.fitsAt] at hf
    exact absurd (by rw [hf.1]) hd
  | block n parent txs => exact ⟨n, parent, txs, rfl⟩

/-! ## Notarized blockchains -/

section Notarized

variable (C : Config Process)

/-- A notarized blockchain in a set of messages is a notarized blockchain in a
larger set. -/
theorem NotarizedChain.mono {M N : Set (Message Process Tx)} (hMN : M ⊆ N)
    {c : List (Block Tx)} (hc : NotarizedChain C M c) : NotarizedChain C N c :=
  ⟨hc.1, fun i hi h1 => HasNotarization.mono hMN (hc.2 i hi h1)⟩

/-- A finalized blockchain in a set of messages is a finalized blockchain in a larger
set. -/
theorem FinalizedChain.mono {M N : Set (Message Process Tx)} (hMN : M ⊆ N)
    {c : List (Block Tx)} (hc : FinalizedChain C M c) : FinalizedChain C N c := by
  rcases hc with h | ⟨hn, h2, hf⟩
  · exact Or.inl h
  · exact Or.inr ⟨hn.mono C hMN, h2, HasFinalization.mono hMN hf⟩

/-- The first `k` blocks of a notarized blockchain are a notarized blockchain,
for 1 ≤ k. -/
theorem NotarizedChain.take {M : Set (Message Process Tx)} {c : List (Block Tx)}
    (hc : NotarizedChain C M c) {k : Nat} (h1 : 1 ≤ k) (hk : k ≤ c.length) :
    NotarizedChain C M (c.take k) := by
  refine ⟨hc.1.take h1 hk, ?_⟩
  intro i hi hi1
  have hi' : i < k := by
    have := List.length_take_of_le hk
    omega
  have e1 : (c.take k)[i]'hi = c[i]'(by omega) := List.getElem_take ..
  rw [e1]
  exact hc.2 i (by omega) hi1

/-- A notarized blockchain with a notarization for ⊥ₕ at the position h =
length is a notarized blockchain. -/
theorem NotarizedChain.append_dummy {M : Set (Message Process Tx)}
    {c : List (Block Tx)} (hc : NotarizedChain C M c)
    (hn : HasNotarization C M c.length (.dummy c.length)) :
    NotarizedChain C M (c ++ [.dummy c.length]) := by
  refine ⟨hc.1.append_dummy, ?_⟩
  intro i hi h1
  by_cases hik : i < c.length
  · rw [List.getElem_append_left hik]
    exact hc.2 i hik h1
  · have hi' : i = c.length := by
      simp at hi
      omega
    subst hi'
    rw [List.getElem_append_right (by omega)]
    simpa using hn

/-- The votes of a set of messages for the blocks of a notarized blockchain are a
notarization for each of its blocks b₁, …, bₕ. -/
theorem NotarizedChain.votesFor {M : Set (Message Process Tx)} {c : List (Block Tx)}
    (hc : NotarizedChain C M c) :
    ∀ i (hi : i < c.length), 1 ≤ i → HasNotarizationIn C (votesFor M c) i (c[i]'hi) := by
  intro i hi h1
  obtain ⟨Q, hQ, hv⟩ := hc.2 i hi h1
  refine ⟨Q, hQ, fun q hq => ?_⟩
  refine ⟨hv q hq, h1, ?_⟩
  exact List.getElem?_eq_getElem hi

/-- The proposal of an honest leader for iteration h, on a notarized blockchain
of length h and with a new block, passes the checks of step 3. -/
theorem proposalPasses_append_block {M : Set (Message Process Tx)}
    {c : List (Block Tx)} (hc : NotarizedChain C M c) {h : Nat}
    (hl : c.length = h) (txs : List Tx) :
    ProposalPasses C h (c ++ [.block h c txs]) (votesFor M c) := by
  subst hl
  refine ⟨hc.1.append_block txs, by simp, ?_, ?_⟩
  · simp
  · intro i hi h1 h2
    rw [List.getElem_append_left h2]
    exact hc.votesFor C i h2 h1

end Notarized

/-! ## Quorums -/

namespace Config

/-- The honest processes of the list `processes` are a quorum. -/
theorem exists_honest_quorum (C : Config Process) :
    ∃ Q, C.IsQuorum Q ∧ ∀ q ∈ Q, C.Honest q := by
  classical
  have hnd := C.processesNodup
  have hbound := C.faultBound
  refine ⟨C.processes.filter (fun p => decide (C.Honest p)), ⟨hnd.filter _, ?_, ?_⟩, ?_⟩
  · intro q hq
    exact (List.mem_filter.1 hq).1
  · -- The faulty processes of the list are at most the faulty processes.
    have hbad : (C.processes.filter (fun p => decide (¬ C.Honest p))).Nodup :=
      hnd.filter _
    have hsub : (C.processes.filter (fun p => decide (¬ C.Honest p))) ⊆ C.faulty := by
      intro x hx
      have := (List.mem_filter.1 hx).2
      simpa [Config.Honest] using this
    have h1 := hbad.length_le_of_subset hsub
    have h2 := List.length_eq_countP_add_countP (fun p => decide (C.Honest p))
      (l := C.processes)
    simp only [List.countP_eq_length_filter, decide_eq_true_eq] at h2
    omega
  · intro q hq
    simpa using (List.mem_filter.1 hq).2

/-- A quorum has an honest process. -/
theorem quorum_has_honest (C : Config Process) {Q : List Process} (hQ : C.IsQuorum Q) :
    ∃ r, r ∈ Q ∧ C.Honest r := by
  obtain ⟨r, hr, _, hh⟩ := quorum_inter_honest C hQ hQ
  exact ⟨r, hr, hh⟩

/-- There is an honest process. -/
theorem exists_honest (C : Config Process) : ∃ r, C.Honest r := by
  obtain ⟨Q, hQ, _⟩ := exists_honest_quorum C
  obtain ⟨r, _, hr⟩ := quorum_has_honest C hQ
  exact ⟨r, hr⟩

end Config

end SimplexLean
