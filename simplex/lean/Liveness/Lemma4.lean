/-
Lemma 4 of the paper (design, Sections 4.2 and 5.2, item 2): synchronized iterations.

If some process entered iteration h by time t, then every honest process entered
h by time max(GST, t+δ).

When a process p enters h ≥ 2, it forwards a notarized blockchain of length h
(`EntryInv.forwarded`). At the end of the time max(GST, t+δ), each honest
process q has this message in its view, by the guard of `tick`. Thus q has a
notarized blockchain of length h. If q were in an iteration below h, it could
enter the next iteration, but the guard of `tick` excludes this step. For h = 1,
each process entered h at time 0.

The proof does not use that p is honest, because a faulty process has no entry
other than the entry into iteration 1.
-/
import Liveness.Run

namespace SimplexLean.Liveness

open PartialSync

variable {Process Tx : Type} [DecidableEq Process] [DecidableEq Tx] {T : Timing}
  {C : Config Process} {ρ : Run Process Tx T C}

/-- The core of Lemma 4, in the snapshot of the time τ. Let p have an entry into h by
time t in this state, and let max(GST, t+δ) ≤ τ. Then each honest process q entered
h by time τ. -/
theorem lemma4_snap {p q : Process} {h t τ j : Nat} (hp : EnteredBy (ρ j) p h t)
    (hτ : max T.gst (t + T.delta) ≤ τ) (hs : ρ.IsSnap τ j) (hq : C.Honest q) :
    EnteredBy (ρ j) q h τ := by
  obtain ⟨e, he, het⟩ := hp
  have hT := ρ.timeInv j
  have hnow : (ρ j).now = τ := hs.1
  by_cases hit : h ≤ (ρ j).iteration q
  · obtain ⟨e', he'⟩ := hT.entered_ex q h (hT.entered_le p h e he).1 hit
    exact ⟨e', he', by have := (hT.entered_le q h e' he').2.2; omega⟩
  · exfalso
    have h2 : 2 ≤ h := by
      have := hT.iter_pos q
      omega
    obtain ⟨c, S, hm, hst, hlen⟩ := (ρ.entryInv j).forwarded p h e he h2
    have hr := Refinement.PartialSyncToAsync.reachable_toStateNF (ρ.reachable j)
    have hv : Message.notarized p c S ∈ (ρ j).view q := hs.delivered hq hm (by omega)
    have hnc := Async.notarizedChain_of_forwarded hr hm hv
    have hc' : NotarizedChain C ((ρ j).view q) (c.take ((ρ j).iteration q + 1)) :=
      NotarizedChain.take C hnc (by omega) (by omega)
    have hlen' : (c.take ((ρ j).iteration q + 1)).length = (ρ j).iteration q + 1 :=
      List.length_take_of_le (by omega)
    exact hs.noNext hq _ _ ⟨hc', hlen', fun _ => ⟨hc', hlen'⟩⟩

/-- Lemma 4: if a process entered iteration h by time t, then every honest process
entered h by time max(GST, t+δ). -/
theorem lemma4_syncIterations {p q : Process} {h t : Nat} (hq : C.Honest q)
    (hp : ρ.Entered p h t) :
    ρ.By (max T.gst (t + T.delta)) (fun s => EnteredBy s q h (max T.gst (t + T.delta))) := by
  refine Run.by_of_snap (fun s s' hm hs => hs.mono hm) (fun j hs => ?_)
  exact lemma4_snap (Run.enteredBy_of_by (Run.by_of_entered hp) (by omega) hs)
    (Nat.le_refl _) hs hq

end SimplexLean.Liveness
