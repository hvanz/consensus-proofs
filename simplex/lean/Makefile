.PHONY: all setup build check coverage reachable axioms clean

all: build

setup:
	lake update

build:
	lake build

ASYNC_ACTIONS = checkProposal fireTimer nextIteration deliver faultyStep input

PSYNC_ACTIONS = $(ASYNC_ACTIONS) tick

# A text check only: it catches a deleted run step, and proves nothing itself.
coverage:
	@for a in $(ASYNC_ACTIONS); do \
		grep -q "\.$$a " Async/Examples.lean || \
			{ echo "coverage: Async action $$a appears in no run"; exit 1; }; \
	done
	@for a in $(PSYNC_ACTIONS); do \
		grep -q "\.$$a" PartialSync/Examples.lean || \
			{ echo "coverage: PartialSync action $$a appears in no run"; exit 1; }; \
	done
	@echo "coverage: all 6 Async and 7 PartialSync actions appear in a run"

# The modules are in `CHAIN_DIRS`, one directory for each part of the work.
CHAIN_DIRS = $(wildcard Prelude Core Async PartialSync Refinement Safety Liveness Probability)

LEAN_SOURCES = SimplexLean.lean $(CHAIN_DIRS)

# The root module must import each module, so that a client of the root gets
# the full chain.
reachable:
	@for f in $$(find $(CHAIN_DIRS) -name '*.lean'); do \
		m=$$(echo "$$f" | sed -e 's|/|.|g' -e 's|\.lean$$||'); \
		grep -rqh "^import $$m$$" SimplexLean.lean $(CHAIN_DIRS) || \
			{ echo "reachable: no import reaches module $$m"; exit 1; }; \
	done
	@echo "reachable: every module is imported"

# Each main theorem must rest on the three axioms of the standard library and
# nothing else. A theorem that uses fewer of them, or none, passes too.
MAIN_THEOREMS = \
	SimplexLean.Async.Examples.run_finalizes \
	SimplexLean.Async.Examples.run_forgery \
	SimplexLean.Async.Examples.run_lateVote \
	SimplexLean.Async.Examples.run_lateOwnCopy \
	SimplexLean.PartialSync.Examples.run_nextIteration \
	SimplexLean.Config.quorum_inter_honest \
	SimplexLean.Async.sent_honest \
	SimplexLean.Async.sent_put_by_sender \
	SimplexLean.Async.lemma1_noForgery \
	SimplexLean.Async.vote_unique \
	SimplexLean.Async.finalize_dummy_excl \
	SimplexLean.Async.lemma2_notarizedUnique \
	SimplexLean.Async.lemma3_noDummyNotarization \
	SimplexLean.Async.theorem2_consistency \
	SimplexLean.Refinement.PartialSyncToAsync.reachable_toState \
	SimplexLean.Refinement.partialSync_noForgery \
	SimplexLean.Refinement.partialSync_notarizedUnique \
	SimplexLean.Refinement.partialSync_noDummyNotarization \
	SimplexLean.Refinement.partialSync_consistency \
	SimplexLean.Probability.length_schedules \
	SimplexLean.Probability.theorem4b_runCount \
	SimplexLean.Probability.sum_leadingFaulty \
	SimplexLean.Probability.geomSum_sub_mul \
	SimplexLean.Probability.two_mul_geomSum_le \
	SimplexLean.Probability.theorem5_countingCore \
	SimplexLean.Liveness.lemma4_syncIterations \
	SimplexLean.Liveness.lemma5a_nextIteration \
	SimplexLean.Liveness.lemma5b_finalized \
	SimplexLean.Liveness.lemma6_faultyLeader \
	SimplexLean.Liveness.theorem3_optimistic \
	SimplexLean.Liveness.theorem4a_worstCase \
	SimplexLean.Liveness.theorem5_oneSchedule \
	SimplexLean.Liveness.theorem3_eventually \
	SimplexLean.Liveness.theorem4a_eventually \
	SimplexLean.Liveness.theorem5_eventually \
	SimplexLean.Probability.theorem5_sum \
	SimplexLean.Liveness.Examples.nonZeno_run

axioms:
	@mkdir -p .lake/check
	@{ echo 'import SimplexLean'; \
	   for t in $(MAIN_THEOREMS); do echo "#print axioms $$t"; done; } > .lake/check/axioms.lean
	@lake env lean .lake/check/axioms.lean > .lake/check/axioms.out
	@for t in $(MAIN_THEOREMS); do \
		line=$$(grep -F "'$$t' " .lake/check/axioms.out); \
		case "$$line" in \
			"'$$t' does not depend on any axioms") ;; \
			"'$$t' depends on axioms: ["*"]") \
				rest=$$(echo "$$line" | sed -e 's/^.*axioms: \[//' -e 's/\]$$//' \
					-e 's/propext//g' -e 's/Classical\.choice//g' -e 's/Quot\.sound//g' \
					-e 's/[, ]//g'); \
				[ -z "$$rest" ] || { echo "axioms: $$t rests on more than the three standard axioms"; \
					cat .lake/check/axioms.out; exit 1; } ;; \
			*) echo "axioms: $$t rests on more than the three standard axioms"; \
				cat .lake/check/axioms.out; exit 1 ;; \
		esac; \
	done
	@echo "axioms: each main theorem rests on propext, Classical.choice and Quot.sound at most"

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
