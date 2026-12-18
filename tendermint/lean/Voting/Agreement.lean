/-
Agreement for the `Voting` layer.

`polkaDescent` says that once a value is
committed at a round, no polka for a different value forms at that round or
above. `precommitQuorumAgreement` follows, and Agreement follows from that
and from `decisionHasCommit`.
-/
import Voting.Invariants

namespace TendermintLean.Voting

open TendermintLean.Abstract

variable {Validator Value : Type} {M : Model Validator Value}
  {s : State Validator Value}

/-- Two sets of senders that each contain a quorum share a member.

This is the only place that uses the assumption `quorumIntersection`. -/
theorem quorumsShareSender {S₁ S₂ : Set Validator}
    (h₁ : ∃ Q ∈ M.quorum, Q ⊆ S₁) (h₂ : ∃ Q ∈ M.quorum, Q ⊆ S₂) :
    ∃ e, e ∈ S₁ ∧ e ∈ S₂ := by
  obtain ⟨Q₁, hQ₁, hs₁⟩ := h₁
  obtain ⟨Q₂, hQ₂, hs₂⟩ := h₂
  obtain ⟨e, he⟩ := M.quorumIntersection Q₁ hQ₁ Q₂ hQ₂
  exact ⟨e, hs₁ he.1, hs₂ he.2⟩

/-- A commit for a value implies a polka for it.

Any member of the commit quorum value-precommitted, and a value-precommit
needs a polka at the same round. -/
theorem commitImpliesPolka (h : Inv M s) {w : Value} {r : Nat}
    (hc : ExistsPrecommitQuorum M s.sent (some w) r) :
    ExistsPrevoteQuorum M s.sent (some w) r := by
  obtain ⟨e, he, _⟩ := quorumsShareSender hc hc
  obtain ⟨m, hm, hms⟩ := he
  have hpolka := h.precommitHasPolka m hm.1 (by rw [hm.2.2]; simp)
  rwa [hm.2.1, hm.2.2] at hpolka

/-- Two polkas at one round are for one value. -/
theorem sameRoundPolkaAgreement (h : Inv M s) {v u : Value} {r : Nat}
    (hv : ExistsPrevoteQuorum M s.sent (some v) r)
    (hu : ExistsPrevoteQuorum M s.sent (some u) r) : v = u := by
  obtain ⟨e, he₁, he₂⟩ := quorumsShareSender hv hu
  obtain ⟨m₁, hm₁, hs₁⟩ := he₁
  obtain ⟨m₂, hm₂, hs₂⟩ := he₂
  have heq : m₁ = m₂ :=
    h.voteUniqueness .prevote m₁ hm₁.1 m₂ hm₂.1 (by rw [hs₁, hs₂])
      (by rw [hm₁.2.1, hm₂.2.1])
  rw [heq] at hm₁
  exact Option.some.inj (hm₁.2.2.symm.trans hm₂.2.2)

/-- A polka at or above a commit round is for the committed value.

The proof is course-of-values induction on the polka round. The step picks a
validator in both quorums. That validator value-precommitted `v` at `r` and
value-prevoted `u` at `sr`, so `prevoteJustified` gives either `u = v` or a
polka for `u` strictly below `sr`, on which the induction hypothesis closes
the case. -/
theorem polkaDescent (h : Inv M s) :
    ∀ sr r : Nat, ∀ v u : Value, r ≤ sr →
      ExistsPrecommitQuorum M s.sent (some v) r →
        ExistsPrevoteQuorum M s.sent (some u) sr → v = u := by
  intro sr
  induction sr using Nat.strongRecOn with
  | _ sr ih =>
      intro r v u hle hc hp
      rcases eq_or_lt_of_le hle with rfl | hlt
      · -- Same round: the commit gives a polka, and two polkas agree.
        exact sameRoundPolkaAgreement h (commitImpliesPolka h hc) hp
      · -- Strictly below: one validator did both votes.
        obtain ⟨e, he₁, he₂⟩ := quorumsShareSender hc hp
        obtain ⟨pc, hpc, hpcs⟩ := he₁
        obtain ⟨pv, hpv, hpvs⟩ := he₂
        rcases h.prevoteJustified pc hpc.1 pv hpv.1 (by rw [hpcs, hpvs])
            (by rw [hpc.2.2]; simp) (by rw [hpv.2.2]; simp)
            (by rw [hpc.2.1, hpv.2.1]; exact hlt) with heq | ⟨vr, h1, h2, h3⟩
        · rw [hpc.2.2, hpv.2.2] at heq
          exact Option.some.inj heq
        · rw [hpv.2.2] at h3
          rw [hpc.2.1] at h1
          rw [hpv.2.1] at h2
          exact ih vr h2 r v u h1 hc h3

/-- Any two commits are for one value. -/
theorem precommitQuorumAgreement (h : Inv M s) {v w : Value} {r r₂ : Nat}
    (h₁ : ExistsPrecommitQuorum M s.sent (some v) r)
    (h₂ : ExistsPrecommitQuorum M s.sent (some w) r₂) : v = w := by
  rcases le_total r r₂ with hle | hle
  · exact polkaDescent h r₂ r v w hle h₁ (commitImpliesPolka h h₂)
  · exact (polkaDescent h r r₂ w v hle h₂ (commitImpliesPolka h h₁)).symm

/-- In every reachable state, two validators that have decided agree. -/
theorem agreement [DecidableEq Validator] (h : Reachable M s) :
    Agreement M s := by
  intro p _ q _ hp hq
  obtain ⟨vp, hvp⟩ := Option.ne_none_iff_exists'.1 hp
  obtain ⟨vq, hvq⟩ := Option.ne_none_iff_exists'.1 hq
  have hinv := reachable_inv h
  obtain ⟨rp, hrp⟩ := hinv.decisionHasCommit p vp hvp
  obtain ⟨rq, hrq⟩ := hinv.decisionHasCommit q vq hvq
  rw [hvp, hvq, precommitQuorumAgreement hinv hrp hrq]

end TendermintLean.Voting
