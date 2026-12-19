.PHONY: all setup build check coverage reachable axioms clean

all: build

setup:
	lake update

build:
	lake build

# Each action of each specification must occur in a run of the examples. The
# example files prove that each step of a run is enabled.
SPEC_ACTIONS = propose freshProposal reProposal observation onTimeoutPropose \
	onTimeoutPrecommit decision faultyStep

ASYNC_ACTIONS = proposeAsync waitForValidStep quorumAny onTimeoutPrecommitAt \
	freshProposal reProposal observation onTimeoutPropose decision faultyStep

TIMED_ACTIONS = tPropose tWaitForValidStep tFreshProposal tReProposal tObservation \
	tQuorumAny tDecision tOnTimeoutPropose tOnTimeoutPrecommit tFaultyStep deliver tick

coverage:
	@for a in $(SPEC_ACTIONS); do \
		grep -qE "(\[|, |^[[:space:]]+)\.$$a[ ,]" Spec/Examples.lean || \
			{ echo "coverage: action $$a appears in no run"; exit 1; }; \
	done
	@for a in $(ASYNC_ACTIONS); do \
		grep -qE "(\[|, |^[[:space:]]+)\.$$a[ ,]" Async/Examples.lean || \
			{ echo "coverage: asynchronous action $$a appears in no run"; exit 1; }; \
	done
	@for a in $(TIMED_ACTIONS); do \
		grep -qE "(\[|, |^[[:space:]]+)\.$$a[ ,]" PartialSync/Examples.lean || \
			{ echo "coverage: timed action $$a appears in no run"; exit 1; }; \
	done
	@echo "coverage: all 8 untimed, 10 asynchronous and 12 timed actions appear in a run"

# The library of this package has the root module `FastTendermintLean.lean`.
# Its modules are in `DIRS`, one directory for each part of the proof.
# `LEAN_SOURCES` is each file that the greps below must read.
DIRS = Prelude Core Spec Async PartialSync Termination

LEAN_SOURCES = FastTendermintLean.lean $(DIRS)

# The globs of `FastTendermintLean` build each module of `DIRS`, but the root
# module must also import each one, so that a client of the root gets all the
# proofs.
reachable:
	@for f in $$(find $(DIRS) -name '*.lean'); do \
		m=$$(echo "$$f" | sed -e 's|/|.|g' -e 's|\.lean$$||'); \
		grep -rqh "^import $$m$$" FastTendermintLean.lean $(DIRS) || \
			{ echo "reachable: no import reaches module $$m"; exit 1; }; \
	done
	@echo "reachable: each module is imported"

# Each main theorem must rest on the three axioms of the standard library and
# on nothing else. Lean wraps a long line of its output, so the check joins
# the lines first.
THEOREMS = FastTendermintLean.Spec.agreementThm \
	FastTendermintLean.Spec.noConflictingPolkaThm \
	FastTendermintLean.Spec.validityThm \
	FastTendermintLean.Spec.validBoundedThm \
	FastTendermintLean.Async.asyncAgreementThm \
	FastTendermintLean.PartialSync.refinementThm \
	FastTendermintLean.PartialSync.timedAgreementThm \
	FastTendermintLean.Termination.terminationThm \
	FastTendermintLean.Termination.Examples.termination_not_vacuous

axioms: build
	@mkdir -p .lake/check
	@printf 'import FastTendermintLean\n' > .lake/check/axioms.lean
	@for t in $(THEOREMS); do printf '#print axioms %s\n' $$t >> .lake/check/axioms.lean; done
	@lake env lean .lake/check/axioms.lean > .lake/check/axioms.out
	@tr '\n' ' ' < .lake/check/axioms.out | tr -s ' ' > .lake/check/axioms.flat
	@for t in $(THEOREMS); do \
		grep -qF "'$$t' depends on axioms: [propext, Classical.choice, Quot.sound]" \
			.lake/check/axioms.flat || \
			{ echo "axioms: $$t rests on other axioms"; cat .lake/check/axioms.out; exit 1; }; \
	done
	@echo "axioms: each main theorem rests on propext, Classical.choice and Quot.sound"

check: build coverage reachable axioms
	@if grep -rn --include='*.lean' -E '\bsorry\b|\badmit\b|\bnative_decide\b|^axiom ' $(LEAN_SOURCES); then \
		echo "check: found sorry, admit, native_decide or axiom"; exit 1; \
	else \
		echo "check: no sorry, no admit, no native_decide, no axiom"; \
	fi
	@if grep -rn "import Mathlib" $(LEAN_SOURCES); then \
		echo "check: found a Mathlib import"; exit 1; \
	else \
		echo "check: no Mathlib import"; \
	fi
	@if grep -in "mathlib" lakefile.toml lake-manifest.json; then \
		echo "check: found a Mathlib dependency in the Lake package"; exit 1; \
	else \
		echo "check: the Lake package requires no Mathlib"; \
	fi

clean:
	lake clean
