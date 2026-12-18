/-
Quorum intersection (design, Sections 2.1 and 5.1, item 4): two quorums have an
honest process in common.

The proof is a count on lists with no duplicates. It replaces `Weight.lean` of
Tendermint.
-/
import Core.Types

namespace SimplexLean.Config

variable {Process : Type}

/-- Two quorums Q and Q′ have a list I of common processes, with no duplicates,
and |I| ≥ |Q| + |Q′| − n, where n is the number of processes. -/
theorem quorum_inter_list (C : Config Process) {Q Q' : List Process}
    (hQ : C.IsQuorum Q) (hQ' : C.IsQuorum Q') :
    ∃ I : List Process, I.Nodup ∧ (∀ x ∈ I, x ∈ Q ∧ x ∈ Q')
      ∧ Q.length + Q'.length ≤ C.processes.length + I.length := by
  classical
  obtain ⟨hnd, hsub, _⟩ := hQ
  obtain ⟨hnd', hsub', _⟩ := hQ'
  -- The members of Q′ that are not in Q.
  have hJnd : (Q'.filter (fun x => decide (x ∉ Q))).Nodup := hnd'.filter _
  have hnd2 : (Q ++ Q'.filter (fun x => decide (x ∉ Q))).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, hJnd, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_filter, decide_eq_true_eq] at hb
    exact hb.2 (hab ▸ ha)
  have hsub2 : Q ++ Q'.filter (fun x => decide (x ∉ Q)) ⊆ C.processes := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hsub x hx
    · exact hsub' x (List.mem_filter.mp hx).1
  have h1 := hnd2.length_le_of_subset hsub2
  have h2 := List.length_eq_countP_add_countP (fun x => decide (x ∈ Q)) (l := Q')
  simp only [List.countP_eq_length_filter, List.length_append] at h1 h2
  simp only [decide_eq_true_eq] at h2
  refine ⟨Q'.filter (fun x => decide (x ∈ Q)), hnd'.filter _, ?_, by omega⟩
  intro x hx
  simp only [List.mem_filter, decide_eq_true_eq] at hx
  exact ⟨hx.2, hx.1⟩

/-- Two quorums have an honest process in common, because 3|Q ∩ Q′| ≥ 3|Q| +
3|Q′| − 3n ≥ n > 3f. -/
theorem quorum_inter_honest (C : Config Process) {Q Q' : List Process}
    (hQ : C.IsQuorum Q) (hQ' : C.IsQuorum Q') :
    ∃ r, r ∈ Q ∧ r ∈ Q' ∧ C.Honest r := by
  classical
  obtain ⟨I, hnd, hI, hlen⟩ := quorum_inter_list C hQ hQ'
  have hs := hQ.2.2
  have hs' := hQ'.2.2
  have hbound := C.faultBound
  -- The common processes are more than the faulty processes.
  by_cases hall : ∀ x ∈ I, x ∈ C.faulty
  · exfalso
    have := hnd.length_le_of_subset (fun x hx => hall x hx)
    omega
  · rw [Classical.not_forall] at hall
    obtain ⟨x, hx⟩ := hall
    rw [Classical.not_imp] at hx
    exact ⟨x, (hI x hx.1).1, (hI x hx.1).2, hx.2⟩

end SimplexLean.Config
