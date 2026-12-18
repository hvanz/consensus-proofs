/-!
# A channel with acknowledgments

A sender sends DATA messages to a receiver, and the receiver acknowledges
each DATA message with an ACK message. The state of the model has three
counters.

An informal description of this model says: "the receiver always received
fewer messages than the sender sent". The theorems below prove the repaired
form with "at most": in the initial state, both counters are 0.

This file is the formal source of the example document of the template of
the skill formal-proof-for-humans. Check it with `lean Channel.lean`.
-/

namespace Channel

/-- The state of the model. -/
structure State where
  /-- The number of DATA messages that the sender sent. -/
  sent : Nat
  /-- The number of DATA messages that the receiver received. -/
  rcvd : Nat
  /-- The number of ACK messages that the sender received. -/
  acked : Nat

/-- The initial state: no message was sent. -/
def init : State := ⟨0, 0, 0⟩

/-- The transition rules. The channel delivers the messages in order. -/
inductive Step : State → State → Prop
  /-- The sender sends the next DATA message. -/
  | send (s : State) : Step s { s with sent := s.sent + 1 }
  /-- The receiver receives the next DATA message and sends its ACK. -/
  | receive (s : State) (h : s.rcvd < s.sent) : Step s { s with rcvd := s.rcvd + 1 }
  /-- The sender receives the next ACK message. -/
  | ack (s : State) (h : s.acked < s.rcvd) : Step s { s with acked := s.acked + 1 }

/-- The states that a sequence of steps reaches from the initial state. -/
inductive Reachable : State → Prop
  | init : Reachable init
  | step {s t : State} : Reachable s → Step s t → Reachable t

/-- C1: the receiver received at most as many DATA messages as the sender sent. -/
theorem rcvd_le_sent {s : State} (h : Reachable s) : s.rcvd ≤ s.sent := by
  induction h with
  | init => exact Nat.le_refl 0
  | step _ hstep ih =>
    cases hstep with
    | send => exact Nat.le_succ_of_le ih
    | receive hlt => exact hlt
    | ack => exact ih

/-- C2: the sender received at most as many ACK messages as the receiver received DATA messages. -/
theorem acked_le_rcvd {s : State} (h : Reachable s) : s.acked ≤ s.rcvd := by
  induction h with
  | init => exact Nat.le_refl 0
  | step _ hstep ih =>
    cases hstep with
    | send => exact ih
    | receive => exact Nat.le_succ_of_le ih
    | ack hlt => exact hlt

/-- C3: the sender received at most as many ACK messages as it sent DATA messages. -/
theorem acked_le_sent {s : State} (h : Reachable s) : s.acked ≤ s.sent :=
  Nat.le_trans (acked_le_rcvd h) (rcvd_le_sent h)

end Channel
