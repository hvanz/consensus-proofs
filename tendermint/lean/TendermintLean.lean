/-
A Lean model of Tendermint single-height consensus.

Five layers and four refinement proofs: `Voting <- Operational <- Byzantine
<- Async <- PartialSync`. Agreement is proved on the Voting layer and transfers
down to `PartialSync`. Termination is proved on `PartialSync`. See
`README.md`, `docs/tla-correspondence.md` and the documents in `docs/explain/`.
-/
import Prelude.Weight
import Prelude.Temporal
import Core.Types

import Voting.Model
import Voting.Spec
import Voting.Invariants
import Voting.Agreement
import Voting.Examples

import Operational.Spec
import Operational.Invariants

import Byzantine.Model
import Byzantine.Spec
import Byzantine.Examples

import Async.Model
import Async.UnitWeights
import Async.Spec
import Async.Invariants
import Async.Examples

import PartialSync.Types
import PartialSync.Model
import PartialSync.Spec

import Refinement.OperationalToVoting
import Refinement.ByzantineToOperational
import Refinement.ByzantineAgreement
import Refinement.AsyncToByzantine
import Refinement.AsyncAgreement
import Refinement.PartialSyncToAsync
import Refinement.PartialSyncAgreement

import Termination.Composition
import Termination.Base
import Termination.Propagation
import Termination.Quiescence
import Termination.Steps
import Termination.Work
import Termination.Clock
import Termination.RoundProgress
import Termination.Timed
import Termination.LockWindow
import Termination.CascadeInv
import Termination.CascadeRegion
import Termination.CascadeCore
import Termination.Cascade
import Termination.CrossRound
import Termination.Dominator
import Termination.Selection
import Termination.LockRetry
import Termination.Theorem
import Termination.Examples
