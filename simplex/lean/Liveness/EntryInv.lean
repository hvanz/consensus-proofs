/-
The messages that a process sends when it enters an iteration (design, Section
5.2, items 2 to 4).

When an honest process enters the iteration h, it forwards a notarized
blockchain, it sends a proposal if it is the leader of h, and it sends a
finalize vote for h − 1 if its timer of h − 1 did not fire. `EntryInv` states
these facts with the send times of the messages. The proofs of Lemmas 4 and 5 read
them. The finalize vote has a bound on the time between two entries, because a
timer of 3Δ cannot fire in a shorter time.
-/
import Liveness.TimeInv

namespace SimplexLean.Liveness

open PartialSync

variable {Process Tx : Type} [DecidableEq Process] [DecidableEq Tx] {T : Timing}
  {C : Config Process}

/-- The facts about the entry into an iteration:
1. a process that entered h ≥ 2 at time e forwarded a notarized blockchain of
   length h, at time e or earlier;
2. the honest leader of h that entered h at time e sent its proposal for h at
   time e;
3. a process that entered h at time e and h+1 at a time before e + 3Δ sent
   ⟨finalize, h⟩, at the time of its entry into h+1 or earlier. -/
structure EntryInv (T : Timing) (C : Config Process)
    (s : PartialSync.State Process Tx) : Prop where
  forwarded : ∀ p h e, s.enteredAt p h = some e → 2 ≤ h →
    ∃ c S, Message.notarized p c S ∈ s.sent
      ∧ s.sentTime (Message.notarized p c S) ≤ e ∧ c.length = h
  proposed : ∀ p h e, s.enteredAt p h = some e → p = C.Leader h → C.Honest p →
    ∃ chain S, Message.propose p h chain S ∈ s.sent
      ∧ s.sentTime (Message.propose p h chain S) = e
  finalized : ∀ p h e e', s.enteredAt p h = some e → s.enteredAt p (h + 1) = some e' →
    e' < e + 3 * T.timerDelta →
    Message.finalize p h ∈ s.sent ∧ s.sentTime (Message.finalize p h) ≤ e'

omit [DecidableEq Process] [DecidableEq Tx] in
/-- The initial state satisfies the invariant. -/
theorem EntryInv.init {s : PartialSync.State Process Tx} (hi : PartialSync.Init T C s) :
    EntryInv T C s := by
  obtain ⟨ha, hnow, hst, hexp, hent⟩ := hi
  have h1 : ∀ p h e, s.enteredAt p h = some e → h = 1 ∧ e = 0 := by
    intro p h e he
    rw [hent p h] at he
    by_cases hh : h = 1
    · simp only [hh, ite_true] at he
      exact ⟨hh, (Option.some.inj he).symm⟩
    · simp only [hh, ite_false] at he
      cases he
  refine ⟨?_, ?_, ?_⟩
  · intro p h e he h2
    obtain ⟨rfl, _⟩ := h1 p h e he
    omega
  · intro p h e he hl hh
    obtain ⟨rfl, rfl⟩ := h1 p h e he
    subst hl
    have hmem : initProposal C ∈ s.sent := by
      rw [ha.2.2.2.2.2.1]
      exact ⟨hh, rfl⟩
    exact ⟨[.genesis, .block 1 [.genesis] []], ∅, hmem, hst _ hmem⟩
  · intro p h e e' he he' _
    obtain ⟨rfl, _⟩ := h1 p h e he
    obtain ⟨h2, _⟩ := h1 p _ e' he'
    omega

/-- The step `tick` keeps the invariant. -/
theorem EntryInv.tick {s : PartialSync.State Process Tx} (hI : EntryInv T C s) :
    EntryInv T C (effect T C .tick s) :=
  ⟨hI.forwarded, hI.proposed, hI.finalized⟩

/-- Each step of `Async` keeps the invariant. -/
theorem EntryInv.step {s : PartialSync.State Process Tx} (hT : TimeInv T C s)
    (hP : Async.PropInv C s.toState) (hI : EntryInv T C s) {a : Async.Action Process Tx}
    (he : Async.enabledNF C a s.toState) : EntryInv T C (effect T C (.step a) s) := by
  by_cases hn : ∃ p c c', a = .nextIteration p c c'
  · obtain ⟨p, c0, c0', rfl⟩ := hn
    have hE : effect T C (.step (.nextIteration p c0 c0')) s =
        { toState := Async.effect C (.nextIteration p c0 c0') s.toState,
          now := s.now,
          sentTime := stamp s,
          timerExpiry := Function.update s.timerExpiry p (s.now + 3 * T.timerDelta),
          enteredAt := Function.update s.enteredAt p
            (Function.update (s.enteredAt p) (s.iteration p + 1) (some s.now)) } := rfl
    have hsent : (effect T C (.step (.nextIteration p c0 c0')) s).sent
        = s.sent ∪ Async.nextMsgs C s.toState p c0 c0' := by
      rw [hE]
      show (Async.effect C (.nextIteration p c0 c0') s.toState).sent = _
      rw [Async.effect_nextIteration]
    -- An old message keeps its place and its send time.
    have hold : ∀ m, m ∈ s.sent → m ∈ (effect T C (.step (.nextIteration p c0 c0')) s).sent
        ∧ (effect T C (.step (.nextIteration p c0 c0')) s).sentTime m = s.sentTime m := by
      intro m hm
      refine ⟨by rw [hsent]; exact Or.inl hm, ?_⟩
      rw [hE]
      exact stamp_of_mem hm
    have hnew : ∀ m, (effect T C (.step (.nextIteration p c0 c0')) s).sentTime m ≤ s.now := by
      intro m
      rw [hE]
      exact stamp_le hT.sentTime_le m
    -- The entries of the new state.
    have hentry : ∀ q h e, (effect T C (.step (.nextIteration p c0 c0')) s).enteredAt q h = some e →
        s.enteredAt q h = some e ∨ (q = p ∧ h = s.iteration p + 1 ∧ e = s.now) := by
      intro q h e hq
      have hq' : Function.update s.enteredAt p
          (Function.update (s.enteredAt p) (s.iteration p + 1) (some s.now)) q h = some e := hq
      by_cases hqp : q = p
      · subst hqp
        rw [Function.update_self] at hq'
        by_cases hh : h = s.iteration q + 1
        · subst hh
          rw [Function.update_self] at hq'
          exact Or.inr ⟨rfl, rfl, (Option.some.inj hq').symm⟩
        · rw [Function.update_of_ne hh] at hq'
          exact Or.inl hq'
      · rw [Function.update_of_ne hqp] at hq'
        exact Or.inl hq'
    have hold_entry : ∀ q h e, s.enteredAt q h = some e →
        (effect T C (.step (.nextIteration p c0 c0')) s).enteredAt q h = some e := by
      intro q h e hq
      have hh := hT.entered_le q h e hq
      show Function.update s.enteredAt p
          (Function.update (s.enteredAt p) (s.iteration p + 1) (some s.now)) q h = some e
      by_cases hqp : q = p
      · subst hqp
        rw [Function.update_self]
        have : h ≠ s.iteration q + 1 := by omega
        rw [Function.update_of_ne this]
        exact hq
      · rw [Function.update_of_ne hqp]
        exact hq
    refine ⟨?_, ?_, ?_⟩
    · intro q h e hq h2
      rcases hentry q h e hq with h1 | ⟨rfl, rfl, rfl⟩
      · obtain ⟨c, S, hm, ht, hl'⟩ := hI.forwarded q h e h1 h2
        obtain ⟨hm', ht'⟩ := hold _ hm
        exact ⟨c, S, hm', by rw [ht']; exact ht, hl'⟩
      · refine ⟨c0, votesFor (s.view q) c0, ?_, hnew _, he.2.1⟩
        rw [hsent]
        exact Or.inr (Or.inl rfl)
    · intro q h e hq hlq hh
      rcases hentry q h e hq with h1 | ⟨rfl, rfl, rfl⟩
      · obtain ⟨c, S, hm, ht⟩ := hI.proposed q h e h1 hlq hh
        obtain ⟨hm', ht'⟩ := hold _ hm
        exact ⟨c, S, hm', by rw [ht']; exact ht⟩
      · have hm : Async.newProposal s.toState q c0' ∈
            (effect T C (.step (.nextIteration q c0 c0')) s).sent := by
          rw [hsent]
          exact Or.inr (Or.inr (Or.inr ⟨hlq, rfl⟩))
        have hnot : Async.newProposal s.toState q c0' ∉ s.sent := by
          intro hmem
          have := (hP q _ _ _ hmem).2.2.1
          omega
        have hst : (effect T C (.step (.nextIteration q c0 c0')) s).sentTime
            (Async.newProposal s.toState q c0') = s.now := by
          rw [hE]
          show stamp s _ = _
          unfold stamp
          simp [hnot]
        exact ⟨_, _, hm, hst⟩
    · intro q h e e' hq hq' hlt
      rcases hentry q h e hq with h1 | ⟨rfl, rfl, rfl⟩
      · rcases hentry q (h + 1) e' hq' with h2 | ⟨rfl, h3, rfl⟩
        · obtain ⟨hm, ht⟩ := hI.finalized q h e e' h1 h2 hlt
          obtain ⟨hm', ht'⟩ := hold _ hm
          exact ⟨hm', by rw [ht']; exact ht⟩
        · -- The process q enters h+1 at the current time, and it entered h at e.
          have hh := hT.entered_le q h e h1
          have hiter : h = s.iteration q := by omega
          subst hiter
          obtain ⟨e0, he0, hexp⟩ := hT.expiry q
          have hee : e = e0 := Option.some.inj (h1.symm.trans he0)
          subst hee
          have hnf : s.timerFired q = false := by
            cases hf : s.timerFired q with
            | false => rfl
            | true =>
              have := hT.fired_le q hf
              omega
          refine ⟨?_, hnew _⟩
          rw [hsent]
          exact Or.inr (Or.inr (Or.inl ⟨hnf, rfl⟩))
      · -- The entry into h is the new entry, and the entry into h+1 is impossible.
        exfalso
        rcases hentry q (s.iteration q + 1 + 1) e' hq' with h2 | ⟨_, h3, _⟩
        · have := (hT.entered_le q _ e' h2).2.1
          omega
        · omega
  · have hn' : ∀ p c c', a ≠ .nextIteration p c c' := fun p c c' h => hn ⟨p, c, c', h⟩
    obtain ⟨hnow, hexp, hent⟩ := effect_step_frame (T := T) (C := C) (s := s) hn'
    have hold : ∀ m, m ∈ s.sent → m ∈ (effect T C (.step a) s).sent
        ∧ (effect T C (.step a) s).sentTime m = s.sentTime m :=
      fun m hm => ⟨sent_subset_effect_step a hm, sentTime_effect_step a hm⟩
    refine ⟨?_, ?_, ?_⟩
    · intro q h e hq h2
      rw [hent] at hq
      obtain ⟨c, S, hm, ht, hl'⟩ := hI.forwarded q h e hq h2
      obtain ⟨hm', ht'⟩ := hold _ hm
      exact ⟨c, S, hm', by rw [ht']; exact ht, hl'⟩
    · intro q h e hq hlq hh
      rw [hent] at hq
      obtain ⟨c, S, hm, ht⟩ := hI.proposed q h e hq hlq hh
      obtain ⟨hm', ht'⟩ := hold _ hm
      exact ⟨c, S, hm', by rw [ht']; exact ht⟩
    · intro q h e e' hq hq' hlt
      rw [hent] at hq hq'
      obtain ⟨hm, ht⟩ := hI.finalized q h e e' hq hq' hlt
      obtain ⟨hm', ht'⟩ := hold _ hm
      exact ⟨hm', by rw [ht']; exact ht⟩

/-- Each reachable state satisfies the invariant. -/
theorem entryInv_of_reachable {s : PartialSync.State Process Tx}
    (hr : PartialSync.ReachableNF T C s) : EntryInv T C s := by
  induction hr with
  | init hi => exact EntryInv.init hi
  | @step s0 a hs _ he ih =>
    cases a with
    | tick => exact ih.tick
    | step a' =>
      exact ih.step (timeInv_of_reachable hs)
        (Async.propInv_of_reachable (Refinement.PartialSyncToAsync.reachable_toStateNF hs)) he.1

end SimplexLean.Liveness
