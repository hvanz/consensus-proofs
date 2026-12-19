/-
Lemmas 2 and 3 of the paper (design, Sections 4.1 and 5.1, item 5), over the honest
view: the union of the views of the honest processes.

* Lemma 2: the honest view does not have a notarization for each of two distinct
  blocks b and b′ of the same height, if neither is the dummy block.
* Lemma 3: if the honest view has a finalization for h, it has no notarization for
  ⊥ₕ.

Two quorums have an honest process in common. By Lemma 1, this process sent each
of its two votes. By the vote facts, it sends at most one of them.
-/
import Safety.Quorum
import Safety.Pool
import Safety.Votes

namespace SimplexLean

variable {Process Tx : Type}

/-! ## The honest view -/

/-- The honest view is the union of the views of the honest processes (design,
Section 2.5). -/
def honestView (C : Config Process) (s : Async.State Process Tx) :
    Set (Message Process Tx) :=
  {m | ∃ p, C.Honest p ∧ m ∈ s.view p}

/-- The view of an honest process is a part of the honest view. -/
theorem view_subset_honestView {C : Config Process} {s : Async.State Process Tx}
    {p : Process} (hp : C.Honest p) : s.view p ⊆ honestView C s :=
  fun _ hm => ⟨p, hp, hm⟩

/-- A notarization in a smaller set of messages is a notarization in a larger
set. -/
theorem HasNotarization.mono {C : Config Process} {M N : Set (Message Process Tx)}
    (hMN : M ⊆ N) {h : Nat} {b : Block Tx} (hn : HasNotarization C M h b) :
    HasNotarization C N h b := by
  obtain ⟨Q, hQ, hv⟩ := hn
  exact ⟨Q, hQ, fun q hq => hMN (hv q hq)⟩

/-- A finalization in a smaller set of messages is a finalization in a larger
set. -/
theorem HasFinalization.mono {C : Config Process} {M N : Set (Message Process Tx)}
    (hMN : M ⊆ N) {h : Nat} (hf : HasFinalization C M h) :
    HasFinalization C N h := by
  obtain ⟨Q, hQ, hv⟩ := hf
  exact ⟨Q, hQ, fun q hq => hMN (hv q hq)⟩

namespace Async

variable [DecidableEq Process] [DecidableEq Tx] {C : Config Process}
  {s : State Process Tx}

/-- Lemma 1 for the honest view: a message with an honest sender in the honest
view is in the pool. -/
theorem lemma1_honestView (hr : ReachableNF C s) {m : Message Process Tx}
    (hm : m ∈ honestView C s) (hh : C.Honest m.sender) : m ∈ s.sent := by
  obtain ⟨p, hp, hm⟩ := hm
  exact lemma1_noForgeryNF hr hp hm hh

/-! ## Lemmas 2 and 3 -/

/-- Lemma 2: let b and b′ be two distinct blocks, and let neither be ⊥ₕ. The honest
view does not have a notarization for b and also a notarization for b′. -/
theorem lemma2_notarizedUniqueNF (hr : ReachableNF C s) (h : Nat) {b b' : Block Tx}
    (hne : b ≠ b') (hb : b ≠ .dummy h) (hb' : b' ≠ .dummy h) :
    ¬ (HasNotarization C (honestView C s) h b ∧ HasNotarization C (honestView C s) h b') := by
  rintro ⟨⟨Q, hQ, hv⟩, ⟨Q', hQ', hv'⟩⟩
  obtain ⟨r, hrQ, hrQ', hrh⟩ := Config.quorum_inter_honest C hQ hQ'
  have h1 := lemma1_honestView hr (hv r hrQ) hrh
  have h2 := lemma1_honestView hr (hv' r hrQ') hrh
  exact hne (vote_uniqueNF hr h1 h2 hb hb')

/-- Lemma 3: if the honest view has a finalization for h, it has no notarization
for ⊥ₕ. -/
theorem lemma3_noDummyNotarizationNF (hr : ReachableNF C s) {h : Nat}
    (hf : HasFinalization C (honestView C s) h) :
    ¬ HasNotarization C (honestView C s) h (.dummy h) := by
  rintro ⟨Q', hQ', hv'⟩
  obtain ⟨Q, hQ, hv⟩ := hf
  obtain ⟨r, hrQ, hrQ', hrh⟩ := Config.quorum_inter_honest C hQ hQ'
  have h1 := lemma1_honestView hr (hv r hrQ) hrh
  have h2 := lemma1_honestView hr (hv' r hrQ') hrh
  exact finalize_dummy_exclNF hr h1 h2

/-- Lemma 2, for each reachable state of the model in which no forgery occurred:
let b and b′ be two distinct blocks, and let neither be ⊥ₕ. The honest view does
not have a notarization for b and also a notarization for b′. -/
theorem lemma2_notarizedUnique {s : State Process Tx} (hr : Reachable C s)
    (hnf : s.forged = false) (h : Nat) {b b' : Block Tx}
    (hne : b ≠ b') (hb : b ≠ .dummy h) (hb' : b' ≠ .dummy h) :
    ¬ (HasNotarization C (honestView C s) h b ∧ HasNotarization C (honestView C s) h b') :=
  lemma2_notarizedUniqueNF (Reachable.toNF C hr hnf) h hne hb hb'

/-- Lemma 3, for each reachable state of the model in which no forgery occurred:
if the honest view has a finalization for h, it has no notarization for ⊥ₕ. -/
theorem lemma3_noDummyNotarization {s : State Process Tx} (hr : Reachable C s)
    (hnf : s.forged = false) {h : Nat} (hf : HasFinalization C (honestView C s) h) :
    ¬ HasNotarization C (honestView C s) h (.dummy h) :=
  lemma3_noDummyNotarizationNF (Reachable.toNF C hr hnf) hf

end Async

end SimplexLean
