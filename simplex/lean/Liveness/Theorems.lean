/-
Theorems 3, 4a and 5 of the paper for one schedule (design, Sections 4.2, 4.3 and 5.2,
item 6), and their ◇ forms.

* Theorem 3: let f = 0, and let t > GST. If tx is pending at each process by time t, then
  by time t+5δ each process has an output that contains tx.
* Theorem 4a: let t > GST, and let tx be pending at each honest process by time t. Let h be
  the highest iteration that an honest process entered by time t. If one of Lₕ₊₁, …, Lₕ₊ₖ
  is honest, then by time t+4δ+k(3Δ+δ) each honest process has an output that contains tx.
* Theorem 5 for one schedule: let tx be pending at each honest process that is in v or later,
  and let no honest process enter v before GST. Let each honest process enter v by time tᵥ.
  If Lᵥ₊ₓ is honest, then by time tᵥ+3δ+X(3Δ+δ) each honest process has an output that
  contains tx.

The proofs follow the paper. The leader that finalizes enters its iteration after tx is
pending, so its blockchain contains tx (`confirm_core`). The proof of Theorem 3 reads the
state at the end of the time t, and it has the two cases of the paper. The proofs of
Theorems 4a and 5 apply Lemma 6 in turn, and then Lemma 5b.

A ◇ form needs the hypothesis that the run is non-Zeno: the clock goes past each time.
Then a state exists where the conclusion of the time bound holds.
-/
import Liveness.Confirm

namespace SimplexLean.Liveness

open PartialSync

/-! ## The highest iteration -/

/-- A function that is bounded by H has a point with its highest value. -/
theorem exists_max_point {Process : Type} (f : Process → Nat) (H : Nat) (hH : ∀ p, f p ≤ H)
    (p0 : Process) : ∃ q0, ∀ p, f p ≤ f q0 := by
  have key : ∀ d p1, H - f p1 ≤ d → ∃ q0, ∀ p, f p ≤ f q0 := by
    intro d
    induction d with
    | zero =>
      intro p1 hd
      exact ⟨p1, fun p => by have := hH p; omega⟩
    | succ d ih =>
      intro p1 hd
      by_cases hex : ∃ p2, f p1 < f p2
      · obtain ⟨p2, hp2⟩ := hex
        exact ih p2 (by omega)
      · refine ⟨p1, fun p => ?_⟩
        by_cases hle : f p ≤ f p1
        · exact hle
        · exact absurd ⟨p, by omega⟩ hex
  exact key (H - f p0) p0 (Nat.le_refl _)

variable {Process Tx : Type} [DecidableEq Process] [DecidableEq Tx] {T : Timing}
  {C : Config Process} {ρ : Run Process Tx T C}

/-! ## The leader that enters after the time t -/

/-- Theorems 3 and 4a, the end of the proof: let tx be pending at each honest process by
time t > GST, and let an honest leader enter h at a time e > t. Then by time e+3δ each
honest process has an output that contains tx. -/
theorem confirm_after {tx : Tx} {t h e : Nat}
    (hpend : ρ.By t (fun s => ∀ p, C.Honest p → tx ∈ s.pending p))
    (hL : C.Honest (C.Leader h)) (hgst : T.gst < t)
    (hent : ∃ i, (ρ i).enteredAt (C.Leader h) h = some e) (hte : t < e) :
    ρ.By (e + 3 * T.delta)
      (fun s => ∀ q, C.Honest q → ∃ l ∈ Outputs C (s.view q), tx ∈ l) := by
  obtain ⟨i0, hi0⟩ := hent
  refine confirm_core (fun _ s => t < s) (Nat.not_lt_zero t) ?_ hL (by omega) ⟨i0, hi0⟩ hte
    (fun i q e' _ h1 => entry_early hL hi0 h1 (Or.inl (by omega)))
  intro i p hp hlt
  have hlt' : t < (ρ i).now := hlt
  exact hpend (i + 1) (Nat.lt_of_lt_of_le hlt' (ρ.now_step i).1) p hp

/-! ## Theorem 3 -/

/-- Theorem 3, optimistic confirmation time: let f = 0, and let t > GST. If tx is pending
at each process by time t, then by time t+5δ each process has an output that contains tx. -/
theorem theorem3_optimistic {tx : Tx} {t : Nat} (hf : C.faulty = []) (hgst : T.gst < t)
    (hpend : ρ.By t (fun s => ∀ p, C.Honest p → tx ∈ s.pending p)) :
    ρ.By (t + 5 * T.delta)
      (fun s => ∀ q, C.Honest q → ∃ l ∈ Outputs C (s.view q), tx ∈ l) := by
  have hhon : ∀ p, C.Honest p := by
    intro p
    show p ∉ C.faulty
    rw [hf]
    exact List.not_mem_nil
  intro i hi
  -- The state at the end of the time t, and the highest iteration of this state.
  obtain ⟨jt, hjt, hst⟩ := ρ.snap_exists (τ := t) (i := i) (by omega)
  have hrt := Refinement.PartialSyncToAsync.reachable_toStateNF (ρ.reachable jt)
  have hTt := ρ.timeInv jt
  obtain ⟨H, hH⟩ := Async.iteration_bounded_of_reachable hrt
  obtain ⟨p0, hp0⟩ := Config.exists_honest C
  obtain ⟨q0, hq0⟩ := exists_max_point (fun p => (ρ jt).iteration p) H hH p0
  obtain ⟨h, hh⟩ : ∃ h, h = (ρ jt).iteration q0 := ⟨_, rfl⟩
  have hmax : ∀ p, (ρ jt).iteration p ≤ h := fun p => by rw [hh]; exact hq0 p
  have hh1 : 1 ≤ h := by rw [hh]; exact hTt.iter_pos q0
  have hnow : (ρ jt).now = t := hst.1
  by_cases hLh : h ≤ (ρ jt).iteration (C.Leader h)
  · -- The leader of h entered h by time t.
    obtain ⟨eL, heL⟩ := hTt.entered_ex (C.Leader h) h hh1 hLh
    have heLt : eL ≤ t := by
      have := (hTt.entered_le (C.Leader h) h eL heL).2.2
      omega
    have h5a := lemma5a_nextIteration (q := C.Leader (h + 1)) (hhon _) (hhon _) hgst
      ⟨jt, eL, heL, heLt⟩
    obtain ⟨e', he', he't⟩ := h5a i (by omega)
    have hte : t < e' := by
      by_cases hle : e' ≤ t
      · exfalso
        have h1 := ρ.entered_snap he' hle hst
        have h2 := (hTt.entered_le (C.Leader (h + 1)) (h + 1) e' h1).2.1
        have h3 := hmax (C.Leader (h + 1))
        omega
      · omega
    exact confirm_after hpend (hhon _) hgst ⟨i, he'⟩ hte i (by omega)
  · -- The leader of h did not enter h by time t.
    obtain ⟨e0, he0⟩ := hTt.entered_ex q0 h hh1 (Nat.le_of_eq hh)
    have he0t : e0 ≤ t := by
      have := (hTt.entered_le q0 h e0 he0).2.2
      omega
    have h4 := lemma4_syncIterations (q := C.Leader h) (hhon _) ⟨jt, e0, he0, he0t⟩
    obtain ⟨e, he, het⟩ := h4 i (by omega)
    have hte : t < e := by
      by_cases hle : e ≤ t
      · exfalso
        have h1 := ρ.entered_snap he hle hst
        have h2 := (hTt.entered_le (C.Leader h) h e h1).2.1
        omega
      · omega
    exact confirm_after hpend (hhon _) hgst ⟨i, he⟩ hte i (by omega)

/-! ## Theorem 4a -/

/-- Theorem 4a, worst-case confirmation time, for one schedule: let t > GST, and let tx be
pending at each honest process by time t. Let h be the highest iteration that an honest
process entered by time t. If Lₕ₊ⱼ is honest for some j with 1 ≤ j ≤ k, then by time
t+4δ+k(3Δ+δ) each honest process has an output that contains tx. -/
theorem theorem4a_worstCase {tx : Tx} {t h k : Nat} (hgst : T.gst < t)
    (hpend : ρ.By t (fun s => ∀ p, C.Honest p → tx ∈ s.pending p))
    (hh1 : ∃ p, C.Honest p ∧ ρ.Entered p h t)
    (hh2 : ∀ p h', C.Honest p → ρ.Entered p h' t → h' ≤ h)
    (hj : ∃ j, 1 ≤ j ∧ j ≤ k ∧ C.Honest (C.Leader (h + j))) :
    ρ.By (t + 4 * T.delta + k * (3 * T.timerDelta + T.delta))
      (fun s => ∀ q, C.Honest q → ∃ l ∈ Outputs C (s.view q), tx ∈ l) := by
  obtain ⟨j, hj1, hjk, hLj⟩ := hj
  obtain ⟨p0, hp0, hent0⟩ := hh1
  -- Lemma 4: each honest process entered h by time t+δ.
  have h4 : ρ.By (t + T.delta) (fun s => ∀ q, C.Honest q → EnteredBy s q h (t + T.delta)) := by
    intro i hi q hq
    obtain ⟨e, he, hle⟩ := lemma4_syncIterations (q := q) hq hent0 i (by omega)
    exact ⟨e, he, by omega⟩
  -- Lemma 6, applied j' times.
  have hchain : ∀ j', ρ.By (t + T.delta + j' * (3 * T.timerDelta + T.delta))
      (fun s => ∀ q, C.Honest q →
        EnteredBy s q (h + j') (t + T.delta + j' * (3 * T.timerDelta + T.delta))) := by
    intro j'
    induction j' with
    | zero => simpa using h4
    | succ j' ih =>
      have e1 : t + T.delta + (j' + 1) * (3 * T.timerDelta + T.delta)
          = t + T.delta + j' * (3 * T.timerDelta + T.delta) + 3 * T.timerDelta + T.delta := by
        rw [Nat.succ_mul]
        omega
      rw [e1]
      intro i hi q hq
      exact lemma6_by hq (by omega) ih i hi
  intro i hi
  have hD : j * (3 * T.timerDelta + T.delta) ≤ k * (3 * T.timerDelta + T.delta) :=
    Nat.mul_le_mul_right _ hjk
  obtain ⟨e, he, het⟩ := hchain j i (by omega) (C.Leader (h + j)) hLj
  have hte : t < e := by
    by_cases hle : e ≤ t
    · exfalso
      have := hh2 (C.Leader (h + j)) (h + j) hLj ⟨i, e, he, hle⟩
      omega
    · omega
  exact confirm_after hpend hLj hgst ⟨i, he⟩ hte i (by omega)

/-! ## Theorem 5 for one schedule -/

/-- Theorem 5 for one schedule: fix an iteration v, and let X be such that Lᵥ₊ₓ is honest.
Let tx be pending at each honest process that is in v or a later iteration. Let no honest
process enter v before GST, and let each honest process enter v by time tᵥ. Then by time
tᵥ+3δ+X(3Δ+δ) each honest process has an output that contains tx.

In the paper, X is the number of faulty leaders in a row from v. The proof does not use
that Lᵥ, …, Lᵥ₊ₓ₋₁ are faulty, so the statement has no such hypothesis. -/
theorem theorem5_oneSchedule {tx : Tx} {v tv X : Nat}
    (hpend : ∀ i p, C.Honest p → v ≤ (ρ i).iteration p → tx ∈ (ρ i).pending p)
    (hnoEarly : ∀ i p e, C.Honest p → (ρ i).enteredAt p v = some e → T.gst ≤ e)
    (hent : ρ.By tv (fun s => ∀ p, C.Honest p → EnteredBy s p v tv))
    (hhonest : C.Honest (C.Leader (v + X))) :
    ρ.By (tv + 3 * T.delta + X * (3 * T.timerDelta + T.delta))
      (fun s => ∀ q, C.Honest q → ∃ l ∈ Outputs C (s.view q), tx ∈ l) := by
  intro i hi
  obtain ⟨p0, hp0⟩ := Config.exists_honest C
  -- The time tᵥ is at least GST.
  obtain ⟨e0, he0, he0t⟩ := hent i (by omega) p0 hp0
  have hgst : T.gst ≤ tv := Nat.le_trans (hnoEarly i p0 e0 hp0 he0) he0t
  -- Lemma 6, applied j times.
  have hchain : ∀ j, ρ.By (tv + j * (3 * T.timerDelta + T.delta))
      (fun s => ∀ q, C.Honest q →
        EnteredBy s q (v + j) (tv + j * (3 * T.timerDelta + T.delta))) := by
    intro j
    induction j with
    | zero => simpa using hent
    | succ j ih =>
      have e1 : tv + (j + 1) * (3 * T.timerDelta + T.delta)
          = tv + j * (3 * T.timerDelta + T.delta) + 3 * T.timerDelta + T.delta := by
        rw [Nat.succ_mul]
        omega
      rw [e1]
      intro i' hi' q hq
      exact lemma6_by hq (by omega) ih i' hi'
  obtain ⟨e, he, het⟩ := hchain X i (by omega) (C.Leader (v + X)) hhonest
  -- The entry of the leader is not before GST.
  obtain ⟨ev, hev, hevt⟩ := hent i (by omega) (C.Leader (v + X)) hhonest
  have hgstE : T.gst ≤ e :=
    Nat.le_trans (hnoEarly i _ ev hhonest hev)
      ((ρ.timeInv i).entered_mono _ v (v + X) ev e hev he (Nat.le_add_right v X))
  -- The entry of the leader is at most δ after each entry of an honest process.
  have hearly : ∀ i' q e', C.Honest q → (ρ i').enteredAt q (v + X) = some e' →
      e ≤ e' + T.delta := by
    intro i' q e' hq he'
    obtain ⟨eq, heq, _⟩ := hent i (by omega) q hq
    have hgq := hnoEarly i q eq hq heq
    have hi1 := (ρ.mono (Nat.le_max_left i i')).entered q v eq heq
    have hi2 := (ρ.mono (Nat.le_max_right i i')).entered q (v + X) e' he'
    have hle := (ρ.timeInv (max i i')).entered_mono q v (v + X) eq e' hi1 hi2
      (Nat.le_add_right v X)
    exact entry_early hhonest he he' (Or.inr (by omega))
  -- Hypothesis 1 for the state 0 fails if v ≤ 1, so v ≥ 2.
  have hQ0 : ¬ v ≤ 1 := by
    intro hv
    have h1 : (ρ 0).iteration p0 = 1 := ρ.init.1.1 p0
    have h2 : (ρ 0).pending p0 = [] := ρ.init.1.2.2.2.1 p0
    have := hpend 0 p0 hp0 (by omega)
    rw [h2] at this
    exact List.not_mem_nil this
  have hfin := confirm_core (fun h' _ => v ≤ h') hQ0
    (fun i' p hp hv => hpend (i' + 1) p hp hv) hhonest hgstE ⟨i, he⟩ (Nat.le_add_right v X)
    hearly
  exact hfin i (by omega)

/-! ## The ◇ forms -/

/-- Theorem 3 in the ◇ form: if the run is non-Zeno, a state exists where each process has
an output that contains tx. -/
theorem theorem3_eventually {tx : Tx} {t : Nat} (hnz : ρ.NonZeno) (hf : C.faulty = [])
    (hgst : T.gst < t) (hpend : ρ.By t (fun s => ∀ p, C.Honest p → tx ∈ s.pending p)) :
    ∃ i, ∀ q, C.Honest q → ∃ l ∈ Outputs C ((ρ i).view q), tx ∈ l :=
  Run.eventually_of_by hnz (theorem3_optimistic hf hgst hpend)

/-- Theorem 4a in the ◇ form. -/
theorem theorem4a_eventually {tx : Tx} {t h k : Nat} (hnz : ρ.NonZeno) (hgst : T.gst < t)
    (hpend : ρ.By t (fun s => ∀ p, C.Honest p → tx ∈ s.pending p))
    (hh1 : ∃ p, C.Honest p ∧ ρ.Entered p h t)
    (hh2 : ∀ p h', C.Honest p → ρ.Entered p h' t → h' ≤ h)
    (hj : ∃ j, 1 ≤ j ∧ j ≤ k ∧ C.Honest (C.Leader (h + j))) :
    ∃ i, ∀ q, C.Honest q → ∃ l ∈ Outputs C ((ρ i).view q), tx ∈ l :=
  Run.eventually_of_by hnz (theorem4a_worstCase hgst hpend hh1 hh2 hj)

/-- Theorem 5 for one schedule, in the ◇ form. -/
theorem theorem5_eventually {tx : Tx} {v tv X : Nat} (hnz : ρ.NonZeno)
    (hpend : ∀ i p, C.Honest p → v ≤ (ρ i).iteration p → tx ∈ (ρ i).pending p)
    (hnoEarly : ∀ i p e, C.Honest p → (ρ i).enteredAt p v = some e → T.gst ≤ e)
    (hent : ρ.By tv (fun s => ∀ p, C.Honest p → EnteredBy s p v tv))
    (hhonest : C.Honest (C.Leader (v + X))) :
    ∃ i, ∀ q, C.Honest q → ∃ l ∈ Outputs C ((ρ i).view q), tx ∈ l :=
  Run.eventually_of_by hnz (theorem5_oneSchedule hpend hnoEarly hent hhonest)

end SimplexLean.Liveness
