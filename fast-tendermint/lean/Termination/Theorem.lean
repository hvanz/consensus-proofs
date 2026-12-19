/-
`TerminationThm`: under `TerminationConditions`, each correct process decides.

Eventually a correct process decides (Theorem 7). A decision leads to the
decision of each correct process: the messages of L36 that the decided process
received are available, `deliver` gives them to each correct process, and then
L36 is true for that process. This part does not use the clock or Agreement.
-/
import Termination.CrossRound

namespace FastTendermintLean.Termination

open FastTendermintLean.PartialSync FastTendermintLean.Temporal

variable {P V : Type} [DecidableEq P] (M : Model P V) (T : Timing)

/-- The messages of L36 for the value `v` are in `E`. -/
def DecIn (E : Set (Msg P V)) (v : V) : Prop :=
  FreshProposalIn M E v ∧ ∃ r, M.LargeIn E r (some v)

/-- The messages of L36 for `v` are available. -/
def SentDec (v : V) (s : State P V) : Prop := DecIn M s.sent v

/-- The process `q` received the messages of L36 for `v`. -/
def RcvdDec (q : P) (v : V) (s : State P V) : Prop := DecIn M (s.rcvd q) v

/-- The messages of L36 for some value are available. -/
def SentDecAny (s : State P V) : Prop := ∃ v, SentDec M v s

/-- The process `q` decided. -/
def Dec (q : P) (s : State P V) : Prop := s.decision q ≠ none

omit [DecidableEq P] in
theorem decIn_mono {E E' : Set (Msg P V)} (h : E ⊆ E') {v : V} (hd : DecIn M E v) :
    DecIn M E' v :=
  ⟨let ⟨r, hr⟩ := hd.1; ⟨r, h hr⟩, let ⟨r, hr⟩ := hd.2; ⟨r, M.largeIn_mono h hr⟩⟩

omit [DecidableEq P] in
/-- `DecSent`: the messages of L36 of a decision are available. -/
theorem decSent {s : State P V} (ht : TermInv M T s) {p : P} (hp : M.Correct p)
    (hd : Dec p s) : SentDecAny M s := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hd
  have h := ht.decisionInRcvd p v hp hv
  exact ⟨v, decIn_mono M (ht.rcvdInSent p hp) h⟩

/-- `DecStable`: a decision stays. -/
theorem decStable {s s' : State P V} (hn : Next M T s s') {q : P} (hd : Dec q s) : Dec q s' := by
  obtain ⟨a, _, rfl⟩ := hn
  cases a with
  | tDecision p v =>
    show (Function.update s.decision p (some v)) q ≠ none
    rw [Function.update_apply]
    split
    · simp
    · exact hd
  | tOnTimeoutPrecommit p r w =>
    simp only [effect, startRound]
    split <;> exact hd
  | tReProposal p v vr =>
    simp only [effect, broadcast]
    split <;> exact hd
  | tOnTimeoutPropose p =>
    simp only [effect, broadcast]
    split <;> exact hd
  | _ => exact hd

omit [DecidableEq P] in
/-- The family of an action is `deliver q` only for `deliver q`. -/
theorem familyOf_deliver {a : Action P V} {q : P} (h : familyOf a = some (.deliver q)) :
    a = .deliver q := by
  cases a <;> simp [familyOf] at h ⊢ <;> exact h

omit [DecidableEq P] in
/-- The family of an action is `tDecision q v` only for `tDecision q v`. -/
theorem familyOf_tDecision {a : Action P V} {q : P} {v : V}
    (h : familyOf a = some (.tDecision q v)) : a = .tDecision q v := by
  cases a <;> simp [familyOf] at h ⊢ <;> exact h

/-- `DeliverLeads`: available messages of L36 lead to their receipt by each
correct process. -/
theorem deliverLeads {σ : Nat → State P V} (hspec : Spec M T σ) {q : P} (hq : M.Correct q)
    (v : V) : LeadsTo σ (SentDec M v) (RcvdDec M q v) := by
  have hinv := fun i => termInvThm M T (reachable_of_spec M T hspec i)
  have hsent : ∀ i, (σ i).sent ⊆ (σ (i + 1)).sent := fun i =>
    (hspec.2.1 i).elim (sent_mono M T) fun h => h ▸ fun _ hm => hm
  have hrcvd : ∀ i, (σ i).rcvd q ⊆ (σ (i + 1)).rcvd q := fun i =>
    (hspec.2.1 i).elim (fun hn => rcvd_mono M T hn q) fun h => h ▸ fun _ hm => hm
  -- A step of `deliver q` gives `q` each available message.
  have hall : ∀ s : State P V, TermInv M T s → s.sent ⊆ (effect M T (.deliver q) s).rcvd q := by
    intro s ht m hm
    show m ∈ Function.update s.rcvd q (s.rcvd q ∪ Available s q) q
    rw [Function.update_self]
    by_cases hr : m ∈ s.rcvd q
    · exact Or.inl hr
    · exact Or.inr ⟨hm, hr, ht.sentTimeBounded m hm⟩
  have key : LeadsTo σ (fun s => SentDec M v s ∧ ¬ RcvdDec M q v s) (RcvdDec M q v) := by
    refine LeadsTo.wf1 (En := FamEnabled M T (.deliver q)) (A := FamStep M T (.deliver q))
      (fun i h => ?_) (fun i h hst => ?_) (fun i h => ?_) (hspec.2.2 _ ?_)
    · by_cases hr : RcvdDec M q v (σ (i + 1))
      · exact Or.inr hr
      · exact Or.inl ⟨decIn_mono M (hsent i) h.1, hr⟩
    · obtain ⟨a, ha, -, heq, -⟩ := hst
      rw [familyOf_deliver ha] at heq
      rw [heq]
      exact decIn_mono M (hall _ (hinv i)) h.1
    · -- Some available message is not in `rcvd q`, so `deliver q` changes the state.
      have hns : ¬ (σ i).sent ⊆ (σ i).rcvd q := fun hs => h.2 (decIn_mono M hs h.1)
      obtain ⟨m, hm, hmr⟩ := Set.not_subset.mp hns
      refine ⟨.deliver q, rfl, ⟨hq, m, hm, hmr, (hinv i).sentTimeBounded m hm⟩, fun heq => hmr ?_⟩
      have := hall _ (hinv i) hm
      rw [heq] at this
      exact this
    · intro p hp
      simp only [Family.agent, Option.some.injEq] at hp
      exact hp ▸ hq
  intro i hi
  by_cases hr : RcvdDec M q v (σ i)
  · exact ⟨i, Nat.le_refl i, hr⟩
  · exact key i ⟨hi, hr⟩

/-- `DecideLeads`: the receipt of the messages of L36 leads to a decision. -/
theorem decideLeads {σ : Nat → State P V} (hspec : Spec M T σ) {q : P} (hq : M.Correct q)
    (v : V) : LeadsTo σ (RcvdDec M q v) (Dec q) := by
  have hrcvd : ∀ i, (σ i).rcvd q ⊆ (σ (i + 1)).rcvd q := fun i =>
    (hspec.2.1 i).elim (fun hn => rcvd_mono M T hn q) fun h => h ▸ fun _ hm => hm
  have key : LeadsTo σ (fun s => RcvdDec M q v s ∧ ¬ Dec q s) (Dec q) := by
    refine LeadsTo.wf1 (En := FamEnabled M T (.tDecision q v)) (A := FamStep M T (.tDecision q v))
      (fun i h => ?_) (fun i h hst => ?_) (fun i h => ?_) (hspec.2.2 _ ?_)
    · by_cases hd : Dec q (σ (i + 1))
      · exact Or.inr hd
      · exact Or.inl ⟨decIn_mono M (hrcvd i) h.1, hd⟩
    · obtain ⟨a, ha, -, heq, -⟩ := hst
      rw [familyOf_tDecision ha] at heq
      rw [heq]
      show (Function.update (σ i).decision q (some v)) q ≠ none
      simp
    · obtain ⟨⟨r, hr⟩, hl⟩ := h.1
      refine ⟨.tDecision q v, rfl, ⟨hq, ⟨r, hr⟩, hl⟩, fun heq => h.2 ?_⟩
      have : (effect M T (.tDecision q v) (σ i)).decision q ≠ none := by
        show (Function.update (σ i).decision q (some v)) q ≠ none
        simp
      rw [heq] at this
      exact this
    · intro p hp
      simp only [Family.agent, Option.some.injEq] at hp
      exact hp ▸ hq
  intro i hi
  by_cases hd : Dec q (σ i)
  · exact ⟨i, Nat.le_refl i, hd⟩
  · exact key i ⟨hi, hd⟩

/-- `AnyLeads`: available messages of L36 lead to the decision of each correct
process. -/
theorem anyLeads {σ : Nat → State P V} (hspec : Spec M T σ) {q : P} (hq : M.Correct q) :
    LeadsTo σ (SentDecAny M) (Dec q) := by
  intro i ⟨v, hv⟩
  exact LeadsTo.trans (deliverLeads M T hspec hq v) (decideLeads M T hspec hq v) i hv

/-- `DecisionPropagates`: the decision of a correct process leads to the
decision of each correct process. -/
theorem decisionPropagates {σ : Nat → State P V} (hspec : Spec M T σ) {p q : P}
    (hp : M.Correct p) (hq : M.Correct q) : LeadsTo σ (Dec p) (Dec q) := fun i hi =>
  anyLeads M T hspec hq i (decSent M T (termInvThm M T (reachable_of_spec M T hspec i)) hp hi)

/-- `EachDecides`: under `TerminationConditions`, each correct process
decides. -/
theorem eachDecides {σ : Nat → State P V} (hspec : Spec M T σ) (hc : TerminationConditions M T)
    {q : P} (hq : M.Correct q) : ∃ i, Dec q (σ i) := by
  obtain ⟨i, p, hp, hd⟩ := someDecidesEv M T hspec hc
  obtain ⟨j, -, hj⟩ := decisionPropagates M T hspec hp hq i hd
  exact ⟨j, hj⟩

/-- `TerminationThm`: each behavior of the timed specification satisfies
`Termination`. -/
theorem terminationThm {σ : Nat → State P V} (hspec : Spec M T σ) : Termination M T σ :=
  fun hc _ hq => eachDecides M T hspec hc hq

end FastTendermintLean.Termination
