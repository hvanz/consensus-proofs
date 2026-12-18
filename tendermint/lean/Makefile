.PHONY: all setup build check coverage reachable axioms clean

all: build

setup:
	lake update

build:
	lake build

VOTING_ACTIONS = propose prevoteNil prevoteValue precommitNil precommitValue \
	decide

ACTIONS = propose prevoteNil onProposalNoPOL onProposalWithPOL \
	onPrevoteQuorumValueFirstTime onPrevoteQuorumValueLateUpdate \
	onPrevoteQuorumNil precommitNil onPrecommitQuorumValue advanceRound \
	skipRound faultyStep

# The `Async` layer is `Byzantine` plus `deliver`, so its list is the 12
# actions above and one more.
ASYNC_ACTIONS = $(ACTIONS) deliver

# A text check only: it catches a deleted run step, and proves nothing itself.
coverage:
	@for a in $(ACTIONS); do \
		grep -q "\.$$a " Byzantine/Examples.lean || \
			{ echo "coverage: action $$a appears in no run"; exit 1; }; \
	done
	@for a in $(VOTING_ACTIONS); do \
		grep -q "\.$$a " Voting/Examples.lean || \
			{ echo "coverage: Voting action $$a appears in no run"; exit 1; }; \
	done
	@for a in $(ASYNC_ACTIONS); do \
		grep -q "\.$$a " Async/Examples.lean || \
			{ echo "coverage: Async action $$a appears in no run"; exit 1; }; \
	done
	@echo "coverage: all 12 Byzantine, 6 Voting and 13 Async actions appear in a run"

# The library of this package has the root module `TendermintLean.lean`. Its
# modules are in `CHAIN_DIRS`, one directory for each part of the chain.
# `LEAN_SOURCES` is each file that the greps below must read.
CHAIN_DIRS = Prelude Core Voting Operational Byzantine Async PartialSync \
	Refinement Termination

LEAN_SOURCES = TendermintLean.lean $(CHAIN_DIRS)

# The globs of `TendermintLean` build each module of `CHAIN_DIRS`, but the root
# module must still import each one, so that a client of the root gets the full
# chain.
reachable:
	@for f in $$(find $(CHAIN_DIRS) -name '*.lean'); do \
		m=$$(echo "$$f" | sed -e 's|/|.|g' -e 's|\.lean$$||'); \
		grep -rqh "^import $$m$$" TendermintLean.lean $(CHAIN_DIRS) || \
			{ echo "reachable: no import reaches module $$m"; exit 1; }; \
	done
	@echo "reachable: every module is imported"

# `partialSync_termination` is the termination theorem of `PartialSync`. Its
# proof must rest on the three axioms of the standard library and nothing else.
# Its two hypotheses, `hfin` and `Spec`, are in its statement.
TERM_AXIOM_LINE = 'TendermintLean.Termination.partialSync_termination' depends on axioms: \
[propext, Classical.choice, Quot.sound]

# `partialSync_agreement` is the agreement theorem of `PartialSync`. Its proof
# must rest on the same three axioms.
PSYNC_AXIOM_LINE = 'TendermintLean.Refinement.partialSync_agreement' depends on axioms: \
[propext, Classical.choice, Quot.sound]

axioms:
	@mkdir -p .lake/check
	@printf 'import Termination.Theorem\n#print axioms TendermintLean.Termination.partialSync_termination\n' \
		> .lake/check/term_axioms.lean
	@lake env lean .lake/check/term_axioms.lean > .lake/check/term_axioms.out
	@grep -qxF "$(TERM_AXIOM_LINE)" .lake/check/term_axioms.out || \
		{ echo "axioms: partialSync_termination rests on more than the three standard axioms"; \
		  cat .lake/check/term_axioms.out; exit 1; }
	@echo "axioms: partialSync_termination rests on propext, Classical.choice and Quot.sound"
	@printf 'import Refinement.PartialSyncAgreement\n#print axioms TendermintLean.Refinement.partialSync_agreement\n' \
		> .lake/check/psync_axioms.lean
	@lake env lean .lake/check/psync_axioms.lean > .lake/check/psync_axioms.out
	@grep -qxF "$(PSYNC_AXIOM_LINE)" .lake/check/psync_axioms.out || \
		{ echo "axioms: partialSync_agreement rests on more than the three standard axioms"; \
		  cat .lake/check/psync_axioms.out; exit 1; }
	@echo "axioms: partialSync_agreement rests on propext, Classical.choice and Quot.sound"

check: build coverage reachable axioms
	@if grep -rn --include='*.lean' -E '\bsorry\b|\bnative_decide\b|^axiom ' $(LEAN_SOURCES); then \
		echo "check: found sorry, native_decide or axiom"; exit 1; \
	else \
		echo "check: no sorry, no native_decide, no axiom"; \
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
