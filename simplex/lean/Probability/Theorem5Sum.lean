/-
Theorem 5 of the paper, the sum over the schedules (design, Sections 4.4 and 5.3, item 2).

Fix the processes, the faulty processes, an iteration v and a number m of iterations.
Fix also the leaders of the iterations other than v, …, v+m−1. A schedule σ of m
iterations gives the leaders of v, …, v+m−1. An adversary picks a run of `PartialSync`
for each schedule σ. The run satisfies hypotheses 1 to 3 of Theorem 5 for one schedule.

* tᵥ(σ) is a time that satisfies hypothesis 3 in the run of σ. The least such time is
  one choice.
* T(σ) is the least time such that, by this time, each honest process has an output that
  contains tx.
* cₘ is 3δ + m(3Δ+δ). The delay D(σ) is min(T(σ) − tᵥ(σ), cₘ), and it is cₘ if T(σ)
  does not exist.

Then 2 · Σ D(σ) ≤ n^m · (7δ + 3Δ), where the sum is over the n^m schedules. In rational
numbers, Σ D(σ) ≤ n^m · (3.5δ + 1.5Δ).

The proof applies the counting core to the bound of Theorem 5 for one schedule. The
number X(σ) of faulty leaders in a row from v is the number x such that the leaders of
v, …, v+x−1 are faulty and the leader of v+x is honest, as long as x < m. Theorem 5 for one
schedule then gives D(σ) ≤ 3δ + X(σ)(3Δ+δ). If X(σ) = m, the definition of the delay gives
D(σ) ≤ cₘ.

The statement does not need the hypothesis that the clock of each run goes past tᵥ(σ) + cₘ.
Without it, a run can stop the clock, so that "by time tᵥ(σ)" holds for each condition,
and D(σ) is 0. Then the bound holds, but it tells nothing about the run.
-/
import Liveness.Theorems
import Probability.SumCount

namespace SimplexLean.Probability

open Liveness PartialSync

variable {Process Tx : Type} [DecidableEq Process] [DecidableEq Tx]

/-! ## The configuration of a schedule -/

/-- The configuration of the schedule σ from the iteration v: the leader of the iteration
v + i is the entry i of σ, and the other leaders and the other fields are those of `C`. -/
def withSchedule (C : Config Process) (v : Nat) (σ : List Process) : Config Process :=
  { C with Leader := fun h => if v ≤ h then σ.getD (h - v) (C.Leader h) else C.Leader h }

omit [DecidableEq Process] in
/-- The leader of the iteration v + X is the entry X of the schedule. -/
theorem withSchedule_leader {C : Config Process} {v X : Nat} {σ : List Process}
    (h : X < σ.length) : (withSchedule C v σ).Leader (v + X) = σ[X] := by
  simp [withSchedule, h]

/-! ## The least time -/

/-- The time n is the least time that satisfies `P`. -/
def IsLeastTime (P : Nat → Prop) (n : Nat) : Prop := P n ∧ ∀ n', P n' → n ≤ n'

/-- If a time satisfies `P`, the least time that satisfies `P` exists. -/
theorem exists_least (P : Nat → Prop) (h : ∃ n, P n) : ∃ n, IsLeastTime P n := by
  obtain ⟨n, hn⟩ := h
  have key : ∀ b, (∃ n, n < b ∧ P n) → ∃ n, IsLeastTime P n := by
    intro b
    induction b with
    | zero =>
      rintro ⟨n, hn, _⟩
      omega
    | succ b ih =>
      rintro ⟨n, hn, hpn⟩
      by_cases hex : ∃ n', n' < b ∧ P n'
      · exact ih hex
      · refine ⟨n, hpn, fun n' hn' => ?_⟩
        by_cases hlt : n' < n
        · exact absurd ⟨n', by omega, hn'⟩ hex
        · omega
  exact key (n + 1) ⟨n, Nat.lt_succ_self n, hn⟩

/-! ## The conditions on a run -/

variable {T : Timing} {C : Config Process}

/-- Hypothesis 3 of Theorem 5: each honest process entered v by time t. -/
def EnteredAllBy (ρ : Run Process Tx T C) (v t : Nat) : Prop :=
  ρ.By t (fun s => ∀ p, C.Honest p → EnteredBy s p v t)

/-- By time t, each honest process has an output that contains tx. -/
def OutputBy (ρ : Run Process Tx T C) (tx : Tx) (t : Nat) : Prop :=
  ρ.By t (fun s => ∀ q, C.Honest q → ∃ l ∈ Outputs C (s.view q), tx ∈ l)

/-! ## The sum -/

/-- **Theorem 5, sum.** Let the adversary pick a run `ρ σ` for each schedule σ of the m
iterations from v, and let the run of σ satisfy hypotheses 1 to 3 of Theorem 5 for one
schedule, with the time `tv σ` for hypothesis 3. Let `D σ` be the delay of σ: the least of
`T(σ) − tv σ` and cₘ, where `T(σ)` is the least time such that, by this time, each honest
process has an output that contains tx, and cₘ if no such time exists. Then 2 · Σ D(σ) is
at most n^m · (7δ + 3Δ). -/
theorem theorem5_sum (T : Timing) (C : Config Process) (tx : Tx) (v m : Nat)
    (ρ : (σ : List Process) → Run Process Tx T (withSchedule C v σ))
    (hpend : ∀ σ ∈ schedules C.processes m, ∀ i p, C.Honest p →
      v ≤ (ρ σ i).iteration p → tx ∈ (ρ σ i).pending p)
    (hnoEarly : ∀ σ ∈ schedules C.processes m, ∀ i p e, C.Honest p →
      (ρ σ i).enteredAt p v = some e → T.gst ≤ e)
    (tv : List Process → Nat)
    (htv : ∀ σ ∈ schedules C.processes m, EnteredAllBy (ρ σ) v (tv σ))
    (D : List Process → Nat)
    (hD : ∀ σ ∈ schedules C.processes m,
      (∀ t, IsLeastTime (OutputBy (ρ σ) tx) t →
        D σ = min (t - tv σ) (3 * T.delta + m * (3 * T.timerDelta + T.delta)))
      ∧ ((∀ t, ¬ OutputBy (ρ σ) tx t) →
        D σ = 3 * T.delta + m * (3 * T.timerDelta + T.delta))) :
    2 * ((schedules C.processes m).map D).sum
      ≤ C.processes.length ^ m * (7 * T.delta + 3 * T.timerDelta) := by
  refine theorem5_countingCore C m T.delta T.timerDelta D fun σ hσ => ?_
  have hlen := (mem_schedules.1 hσ).1
  obtain ⟨hD1, hD2⟩ := hD σ hσ
  have hcap : D σ ≤ 3 * T.delta + m * (3 * T.timerDelta + T.delta) := by
    by_cases hex : ∃ t, OutputBy (ρ σ) tx t
    · obtain ⟨t, ht⟩ := exists_least _ hex
      rw [hD1 t ht]
      exact Nat.min_le_right _ _
    · rw [hD2 fun t ht => hex ⟨t, ht⟩]
      exact Nat.le_refl _
  refine delay_le_of_cases hlen (fun hlt => ?_) hcap
  -- The leader of the iteration v + X is honest.
  have hhonest : (withSchedule C v σ).Honest ((withSchedule C v σ).Leader
      (v + leadingFaulty C.faulty σ)) := by
    rw [withSchedule_leader (by omega)]
    exact notMem_getElem_leadingFaulty (F := C.faulty) (by omega)
  have hone := theorem5_oneSchedule (ρ := ρ σ) (hpend σ hσ) (hnoEarly σ hσ) (htv σ hσ) hhonest
  have hex : ∃ t, OutputBy (ρ σ) tx t := ⟨_, hone⟩
  obtain ⟨t, ht⟩ := exists_least _ hex
  have hle := ht.2 _ hone
  rw [hD1 t ht]
  have := Nat.min_le_left (t - tv σ) (3 * T.delta + m * (3 * T.timerDelta + T.delta))
  omega

end SimplexLean.Probability
