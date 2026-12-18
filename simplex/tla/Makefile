SHELL := /bin/bash

TLAPM := time tlapm --nofp

TLA2TOOLS ?= $(HOME)/bin/tla2tools.jar
TLAPS_LIB = $(shell tlapm --where)
TLC = java -XX:+UseParallelGC -DTLA-Library="$(TLAPS_LIB)" -jar "$(TLA2TOOLS)" -workers auto
SANY = java -DTLA-Library="$(TLAPS_LIB)" -cp "$(TLA2TOOLS)" tla2sany.SANY
CFG ?= $(MC)
METADIR ?= $(or $(TMPDIR),/tmp)/simplex-tlc

MODULES = SimplexAsync SimplexPartialSync SimplexMCBase SimplexAsyncMC SimplexPartialSyncMC

all: parse-all models safety liveness

# Parse each module with SANY.
parse-all:
	@for m in $(MODULES); do \
		out=$$($(SANY) $$m.tla 2>&1) || { echo "$$out"; echo "FAIL: SANY exits with an error on $$m"; exit 1; }; \
		if echo "$$out" | grep -E -i 'error|abort'; then exit 1; fi; \
		echo "$$out" | grep -q "Semantic processing of module $$m$$" || \
			{ echo "$$out"; echo "FAIL: SANY did not process $$m"; exit 1; }; \
	done
	@echo "parse: each module parses"

# The models of design Section 5.4. A model of a property must pass. A
# reachability model and a counterexample model must violate the invariant
# that the target names.
models: tlc-safety tlc-safety-reach tlc-ps tlc-ps-faulty tlc-ps-reach tlc-ps-faulty-reach tlc-lemma5-cex

# The safety model is too large for a search of all states, so TLC checks
# it in simulation mode, on SIM_TRACES random runs of at most 80 steps.
SIM_TRACES ?= 20000
SIM = -simulate num=$(SIM_TRACES) -depth 80
tlc-safety: ; $(MAKE) expect-pass MC=SimplexAsyncMC CFG=SimplexAsyncMC MODE="$(SIM)"
tlc-safety-reach: ; $(MAKE) expect-violation MC=SimplexAsyncMC CFG=SimplexAsyncReach INV=MCNoFinalization MODE="$(SIM)"
tlc-ps: ; $(MAKE) expect-pass MC=SimplexPartialSyncMC CFG=SimplexPartialSyncMC
tlc-ps-faulty: ; $(MAKE) expect-pass MC=SimplexPartialSyncMC CFG=SimplexPartialSyncFaultyMC
tlc-ps-reach: ; $(MAKE) expect-violation MC=SimplexPartialSyncMC CFG=SimplexPartialSyncReach INV=MCUnreachedTheorem3
tlc-ps-faulty-reach: ; $(MAKE) expect-violation MC=SimplexPartialSyncMC CFG=SimplexPartialSyncFaultyReach INV=MCUnreachedTheorem5
tlc-lemma5-cex: ; $(MAKE) expect-violation MC=SimplexPartialSyncMC CFG=SimplexPartialSyncLemma5Counterexample INV=Lemma5ClaimTwoPaper

# The TLAPS proofs of the safety statements (design Section 7.3, step 5).
# tlapm checks only the root module, so each module that has theorems has its
# own target. A module cites the theorems of the modules before it in the list.
PROOF_MODULES = SimplexAsyncBlocks SimplexAsyncQuorum SimplexAsyncEffects SimplexAsyncPool \
	SimplexAsyncVotes SimplexAsyncChains SimplexAsyncSafety SimplexPartialSyncRefinement

safety: safety-complete safety-blocks safety-quorum safety-effects safety-pool safety-votes \
	safety-chains safety-async safety-ps

# A run of tlapm with --nofp reports a step with no proof as proved. The
# summary of a module reports it as an incomplete proof.
safety-complete:
	@for m in $(PROOF_MODULES); do \
		out=$$(tlapm --summary $$m.tla 2>&1) || { echo "$$out"; echo "FAIL: tlapm exits with an error on $$m"; exit 1; }; \
		echo "$$out" | grep -q 'summary of module' || { echo "$$out"; echo "FAIL: no summary for $$m"; exit 1; }; \
		if echo "$$out" | grep -q 'incomplete proof'; then \
			echo "FAIL: incomplete proof in $$m"; exit 1; fi; \
	done
	@echo "safety: no incomplete proof"

safety-blocks: ; $(TLAPM) SimplexAsyncBlocks.tla
safety-quorum: ; $(TLAPM) SimplexAsyncQuorum.tla
safety-effects: ; $(TLAPM) SimplexAsyncEffects.tla
safety-pool: ; $(TLAPM) SimplexAsyncPool.tla
safety-votes: ; $(TLAPM) SimplexAsyncVotes.tla
safety-chains: ; $(TLAPM) SimplexAsyncChains.tla
safety-async: ; $(TLAPM) SimplexAsyncSafety.tla
safety-ps: ; $(TLAPM) SimplexPartialSyncRefinement.tla

# The TLAPS proofs of the liveness statements (design Section 7.3, step 7).
# The rules of the safety proofs hold here too. The modules of the list are in
# the order of their citations. The modules of Async come first. The modules of
# PartialSync follow, and the last module has the forms with the operator <>.
LIVENESS_MODULES = SimplexAsyncLivenessChains SimplexAsyncLivenessInv SimplexAsyncLivenessProposals \
	SimplexPartialSyncLivenessTime SimplexPartialSyncLivenessInv SimplexPartialSyncLivenessBase \
	SimplexPartialSyncLivenessLemma4 SimplexPartialSyncLivenessLemma5a SimplexPartialSyncLivenessLemma5b \
	SimplexPartialSyncLivenessLemma6 SimplexPartialSyncLivenessPropTx SimplexPartialSyncLivenessConfirm \
	SimplexPartialSyncLivenessTheorem3 SimplexPartialSyncLivenessTheorem4a \
	SimplexPartialSyncLivenessTheorem5 SimplexPartialSyncLivenessEventually

liveness: liveness-complete liveness-chains liveness-async-inv liveness-proposals liveness-time \
	liveness-ps-inv liveness-base liveness-lemma4 liveness-lemma5a liveness-lemma5b liveness-lemma6 \
	liveness-proptx liveness-confirm liveness-theorem3 liveness-theorem4a liveness-theorem5 \
	liveness-eventually

liveness-complete:
	@for m in $(LIVENESS_MODULES); do \
		out=$$(tlapm --summary $$m.tla 2>&1) || { echo "$$out"; echo "FAIL: tlapm exits with an error on $$m"; exit 1; }; \
		echo "$$out" | grep -q 'summary of module' || { echo "$$out"; echo "FAIL: no summary for $$m"; exit 1; }; \
		if echo "$$out" | grep -q 'incomplete proof'; then \
			echo "FAIL: incomplete proof in $$m"; exit 1; fi; \
	done
	@echo "liveness: no incomplete proof"

liveness-chains: ; $(TLAPM) SimplexAsyncLivenessChains.tla
liveness-async-inv: ; $(TLAPM) SimplexAsyncLivenessInv.tla
liveness-proposals: ; $(TLAPM) SimplexAsyncLivenessProposals.tla
liveness-time: ; $(TLAPM) SimplexPartialSyncLivenessTime.tla
liveness-ps-inv: ; $(TLAPM) SimplexPartialSyncLivenessInv.tla
liveness-base: ; $(TLAPM) SimplexPartialSyncLivenessBase.tla
liveness-lemma4: ; $(TLAPM) SimplexPartialSyncLivenessLemma4.tla
liveness-lemma5a: ; $(TLAPM) SimplexPartialSyncLivenessLemma5a.tla
liveness-lemma5b: ; $(TLAPM) SimplexPartialSyncLivenessLemma5b.tla
liveness-lemma6: ; $(TLAPM) SimplexPartialSyncLivenessLemma6.tla
liveness-proptx: ; $(TLAPM) SimplexPartialSyncLivenessPropTx.tla
liveness-confirm: ; $(TLAPM) SimplexPartialSyncLivenessConfirm.tla
liveness-theorem3: ; $(TLAPM) SimplexPartialSyncLivenessTheorem3.tla
liveness-theorem4a: ; $(TLAPM) SimplexPartialSyncLivenessTheorem4a.tla
liveness-theorem5: ; $(TLAPM) SimplexPartialSyncLivenessTheorem5.tla
liveness-eventually: ; $(TLAPM) SimplexPartialSyncLivenessEventually.tla

expect-pass:
	@out=$$($(TLC) $(MODE) -metadir "$(METADIR)/$(CFG)" -config $(CFG).cfg $(MC).tla 2>&1); status=$$?; \
	echo "$$out" | grep -E 'distinct states found|depth of the complete|states checked'; \
	if echo "$$out" | grep -q -E 'is violated|^Error'; then \
		echo "$$out" | tail -40; echo "FAIL: $(CFG)"; exit 1; fi; \
	if [ $$status -ne 0 ] || ! echo "$$out" | grep -q '^Finished in'; then \
		echo "$$out" | tail -40; echo "FAIL: $(CFG) (exit status $$status, or no completion line)"; exit 1; fi; \
	echo "PASS: $(CFG)"

expect-violation:
	@out=$$($(TLC) $(MODE) -metadir "$(METADIR)/$(CFG)" -config $(CFG).cfg $(MC).tla 2>&1); \
	echo "$$out" | grep -E 'distinct states found|states checked'; \
	if ! echo "$$out" | grep -q "Invariant $(INV) is violated"; then \
		echo "$$out" | tail -40; echo "FAIL: $(CFG) did not violate $(INV)"; exit 1; fi; \
	echo "PASS: $(CFG) violates $(INV), as expected"

tlc:
	@[ -n "$(MC)" ] || { echo 'usage: make tlc MC=<module> [CFG=<config>]   names carry no extension'; exit 2; }
	@[ -r "$(TLA2TOOLS)" ] || { echo 'cannot read $(TLA2TOOLS); set TLA2TOOLS=/path/to/tla2tools.jar'; exit 2; }
	$(TLC) $(MODE) -metadir "$(METADIR)/$(CFG)" -config $(CFG).cfg $(MC).tla

# Parse one module with SANY, for example after a change to a comment.
parse:
	@[ -n "$(MOD)" ] || { echo 'usage: make parse MOD=<module>   the name carries no extension'; exit 2; }
	@[ -r "$(TLA2TOOLS)" ] || { echo 'cannot read $(TLA2TOOLS); set TLA2TOOLS=/path/to/tla2tools.jar'; exit 2; }
	$(SANY) $(MOD).tla

.PHONY: all parse-all models tlc-safety tlc-safety-reach tlc-ps tlc-ps-faulty tlc-ps-reach \
	tlc-ps-faulty-reach tlc-lemma5-cex expect-pass expect-violation tlc parse \
	safety safety-complete safety-blocks safety-quorum safety-effects safety-pool safety-votes \
	safety-chains safety-async safety-ps \
	liveness liveness-complete liveness-chains liveness-async-inv liveness-proposals liveness-time \
	liveness-ps-inv liveness-base liveness-lemma4 liveness-lemma5a liveness-lemma5b liveness-lemma6 \
	liveness-proptx liveness-confirm liveness-theorem3 liveness-theorem4a liveness-theorem5 \
	liveness-eventually
