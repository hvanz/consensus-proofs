/-
A Lean model of Simplex, the consensus protocol of Chan and Pass ("Simplex
Consensus: A Simple and Fast Consensus Protocol", TCC 2023).

Two levels: `Async` has no clock, and `PartialSync` adds the clock and the
deadlines. See `../design.md`.
-/
import Prelude.Set
import Prelude.Update
import Core.Types

import Async.Spec
import Async.Examples

import PartialSync.Spec
import PartialSync.Examples

import Safety.Quorum
import Safety.Effects
import Safety.Pool
import Safety.Votes
import Safety.Notarization
import Safety.Consistency

import Refinement.PartialSyncToAsync
import Refinement.PartialSyncConsistency

import Liveness.Chains
import Liveness.AsyncInv
import Liveness.TimeInv
import Liveness.EntryInv
import Liveness.Run
import Liveness.Lemma4
import Liveness.Lemma5
import Liveness.Lemma6
import Liveness.Confirm
import Liveness.Theorems
import Liveness.Examples

import Probability.Schedules
import Probability.FaultyRuns
import Probability.RunCount
import Probability.LeadingFaulty
import Probability.SumCount
import Probability.Theorem5Sum
