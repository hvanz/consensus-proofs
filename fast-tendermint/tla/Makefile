SHELL := /bin/bash

# Run each target from this directory. See README.md.

TLA2TOOLS ?= $(HOME)/bin/tla2tools.jar
TLAPS_LIB = $(shell tlapm --where)
TLC = java -XX:+UseParallelGC -DTLA-Library="$(TLAPS_LIB)" -jar "$(TLA2TOOLS)"
SANY = java -DTLA-Library="$(TLAPS_LIB)" -cp "$(TLA2TOOLS)" tla2sany.SANY

# Extra flags for tlapm. At a high load, an ENABLED step of
# FastTendermintPartialSyncTerminationNonZenoStep can time out. Then use
# TLAPMFLAGS="--stretch 4", which multiplies each backend timeout by 4.
TLAPMFLAGS ?=

SPEC  := FastTendermint
ASYNC := $(SPEC)Async
PS    := $(SPEC)PartialSync

SAFETY_MODULES := $(SPEC)Counting $(SPEC)Proofs $(SPEC)SafetyProofs
ASYNC_MODULES  := $(ASYNC)Proofs
TERM_MODULES   := $(PS)TerminationBase $(PS)TerminationNonZenoInv \
	$(PS)TerminationNonZenoStep $(PS)TerminationNonZeno \
	$(PS)TerminationRoundInv $(PS)TerminationRoundProgress \
	$(PS)TerminationWithinRoundFrame $(PS)TerminationWithinRoundInv \
	$(PS)TerminationWithinRound $(PS)TerminationCrossRound \
	$(PS)Termination $(PS)Refinement

# The modules with definitions only. The check for axioms reads them too.
DEF_MODULES := $(SPEC)Inv $(ASYNC)Inv $(PS)Inv $(PS)InvRound $(PS)InvWithinRound

all: safety async termination

# The proof check of one module. tlapm exits with status 3 when an
# obligation fails. --nofp checks each obligation again, so an old
# fingerprint cannot hide a failure. tlapm does not report a step without a
# proof, so --summary must show no incomplete proof. Each check starts with
# a positive match, so an empty log cannot pass.
define prove
	tlapm $(TLAPMFLAGS) --nofp $(1).tla > $(1).tlapm.log 2>&1
	grep -qE 'All [0-9]+ obligations proved' $(1).tlapm.log
	tlapm --summary $(1).tla > $(1).summary.log 2>&1
	grep -q 'obligations_count' $(1).summary.log
	! grep -q 'incomplete proof' $(1).summary.log
endef

# The proofs must use no assumption other than the ASSUME statements of
# FastTendermint.tla and FastTendermintPartialSync.tla.
define no_axioms
	! grep -nE '^ASSUME|^[[:space:]]*(ASSUMPTION|AXIOM)|OMITTED' $(addsuffix .tla,$(1))
endef

# Agreement, Validity and valid_p.round <= round_p for Spec.
safety:
	$(call prove,$(SPEC)Counting)
	$(call prove,$(SPEC)Proofs)
	$(call prove,$(SPEC)SafetyProofs)
	$(call no_axioms,$(SAFETY_MODULES) $(SPEC)Inv)

# Agreement for the asynchronous layer. tlapm does not check the proofs of
# the modules that a module extends, so this target checks safety first.
async: safety
	$(call prove,$(ASYNC)Proofs)
	$(call no_axioms,$(ASYNC_MODULES) $(ASYNC)Inv)

# Termination, the refinement of the asynchronous layer and Agreement for
# the timed specification. tlapm checks only the root module, so each module
# has its own run, in the order of the dependencies. This took 40 minutes on
# an Apple M4 Pro with 14 cores. The refinement uses AsyncAgreementThm, so
# this target checks async first.
termination: async
	$(call prove,$(PS)TerminationBase)
	$(call prove,$(PS)TerminationNonZenoInv)
	$(call prove,$(PS)TerminationNonZenoStep)
	$(call prove,$(PS)TerminationNonZeno)
	$(call prove,$(PS)TerminationRoundInv)
	$(call prove,$(PS)TerminationRoundProgress)
	$(call prove,$(PS)TerminationWithinRoundFrame)
	$(call prove,$(PS)TerminationWithinRoundInv)
	$(call prove,$(PS)TerminationWithinRound)
	$(call prove,$(PS)TerminationCrossRound)
	$(call prove,$(PS)Termination)
	$(call prove,$(PS)Refinement)
	$(call no_axioms,$(TERM_MODULES) $(DEF_MODULES))

# The TLC gates of Spec. Each coverage guard MUST be violated, or the run
# did not get to the rule or the case that it names. The skip probe takes
# some minutes.
define tlc_ok
	$(TLC) -workers auto -metadir states_$(1) $(3) \
	  -config $(SPEC)$(1).cfg $(2).tla > $(SPEC)$(1).log 2>&1
	grep -q 'No error has been found' $(SPEC)$(1).log
endef
define tlc_violated
	! $(TLC) -workers auto -metadir states_$(1) $(4) \
	  -config $(SPEC)$(1).cfg $(2).tla > $(SPEC)$(1).log 2>&1
	grep -q '$(3)' $(SPEC)$(1).log
endef
check:
	@[ -r "$(TLA2TOOLS)" ] || { echo 'cannot read $(TLA2TOOLS); set TLA2TOOLS=/path/to/tla2tools.jar'; exit 2; }
	# 1. Coverage guards. Each one MUST be violated.
	$(call tlc_violated,CovL49,$(SPEC)MC,Action property MCNoL49 is violated)
	$(call tlc_violated,CovL41,$(SPEC)MC,Action property MCNoL41 is violated)
	$(call tlc_violated,CovFaulty,$(SPEC)MC,Invariant MCNoFaultyMessage is violated,-simulate num=1000 -depth 40)
	$(call tlc_violated,InvEsc,$(SPEC)InvMC,Invariant MCNoEscapee is violated)
	$(call tlc_violated,InvOther,$(SPEC)InvMC,Invariant MCNoOtherAbove is violated)
	$(call tlc_violated,CovInvalid,$(SPEC)MC,Invariant MCNoInvalidProposal is violated)
	# 2. Exhaustive, n = 3, f = 0, rounds 0 to 2. Each run MUST pass.
	$(call tlc_ok,Small,$(SPEC)MC)
	$(call tlc_ok,InvSmall,$(SPEC)InvMC)
	# 3. The probes, n = 6, f = 1. Each run MUST pass.
	$(call tlc_ok,Ce,$(SPEC)MC)
	$(call tlc_ok,ValidAbove,$(SPEC)MC)
	$(call tlc_ok,InvCe,$(SPEC)InvMC)
	$(call tlc_ok,InvSkip,$(SPEC)InvMC)
	$(call tlc_ok,InvValidity,$(SPEC)InvMC)

# The TLC gates of the asynchronous and timed layers. They take about one
# hour. Each run MUST give the message that it names. Each guard and each
# control names a violation.
define tlc_term
	$(TLC) -workers auto -metadir states_$(1) $(4) \
	  -config $(1).cfg $(2).tla > $(1).log 2>&1 || true
	grep -q '$(3)' $(1).log
	! grep -q 'Error: TLC threw\|Error: Evaluating\|Error: Assumption' $(1).log
endef
# A simulation MUST end with exit status 0 and with no error. TLC also
# prints "Finished in" after an error, so that line alone is not sufficient.
define tlc_sim
	$(TLC) -workers auto -metadir states_$(1) $(3) \
	  -config $(1).cfg $(2).tla > $(1).log 2>&1
	grep -q 'Finished in' $(1).log
	! grep -q 'Error' $(1).log
endef
check-term:
	@[ -r "$(TLA2TOOLS)" ] || { echo 'cannot read $(TLA2TOOLS); set TLA2TOOLS=/path/to/tla2tools.jar'; exit 2; }
	$(call tlc_term,$(ASYNC)Reach,$(ASYNC)MC,Invariant MCNoDecision is violated)
	$(call tlc_term,$(ASYNC)ReachL49,$(ASYNC)MC,Action property MCNoL49 is violated)
	$(call tlc_term,$(ASYNC)Small,$(ASYNC)MC,No error has been found)
	$(call tlc_term,$(ASYNC)InvControl,$(ASYNC)InvMC,Invariant EscapeInv is violated)
	$(call tlc_term,$(ASYNC)InvSmall,$(ASYNC)InvMC,No error has been found)
	$(call tlc_term,$(PS)Reach,$(PS)MC,Invariant MCNoDecision is violated)
	$(call tlc_term,$(PS)ReachRound,$(PS)MC,Invariant MCNoRoundChange is violated)
	$(call tlc_term,$(PS)ReachPropose,$(PS)MC,Invariant MCNoLaterProposal is violated)
	$(call tlc_term,$(PS)Gap,$(PS)MC,Invariant MCNoRound3Undecided is violated)
	$(call tlc_term,$(PS)GapControl,$(PS)MC,Invariant MCNoDecision is violated)
	$(call tlc_term,$(PS)Bound,$(PS)MC,No error has been found)
	$(call tlc_term,$(PS)Small,$(PS)MC,No error has been found)
	$(call tlc_term,$(PS)InvSmall,$(PS)InvMC,No error has been found)
	$(call tlc_term,$(PS)InvClockSmall,$(PS)InvMC,No error has been found)
	$(call tlc_term,$(PS)InvRoundSmall,$(PS)InvMC,No error has been found)
	$(call tlc_term,$(PS)WithinRoundControl,$(PS)InvMC,Invariant MCDecideBoundAt1 is violated,-simulate num=40 -depth 300)
	$(call tlc_term,$(PS)WithinRoundProbeDecide,$(PS)InvMC,Invariant MCNoDecisionRound1 is violated)
	$(call tlc_term,$(PS)WithinRoundProbeWait,$(PS)InvMC,Invariant MCNoWaitEnd is violated,-simulate num=40 -depth 300)
	$(call tlc_term,$(PS)WithinRound,$(PS)InvMC,No error has been found)
	# Simulations. A clean run is a probe, not a proof.
	$(call tlc_sim,$(ASYNC)Sim,$(ASYNC)MC,-simulate num=300 -depth 60)
	$(call tlc_sim,$(ASYNC)InvSim,$(ASYNC)InvMC,-simulate num=300 -depth 60)
	$(call tlc_sim,$(PS)ValidAbove,$(PS)MC,-simulate num=500 -depth 200)

# Run TLC on one model, for example a simulation that no gate runs.
tlc:
	@[ -n "$(MC)" ] || { echo 'usage: make tlc MC=<module> CFG=<config> [OPTS=<tlc options>]   names carry no extension'; exit 2; }
	@[ -n "$(CFG)" ] || { echo 'usage: make tlc MC=<module> CFG=<config> [OPTS=<tlc options>]   names carry no extension'; exit 2; }
	@[ -r "$(TLA2TOOLS)" ] || { echo 'cannot read $(TLA2TOOLS); set TLA2TOOLS=/path/to/tla2tools.jar'; exit 2; }
	$(TLC) $(OPTS) -config $(CFG).cfg $(MC).tla

# Parse one module with SANY, for example after a change to a comment.
parse:
	@[ -n "$(MOD)" ] || { echo 'usage: make parse MOD=<module>   the name carries no extension'; exit 2; }
	@[ -r "$(TLA2TOOLS)" ] || { echo 'cannot read $(TLA2TOOLS); set TLA2TOOLS=/path/to/tla2tools.jar'; exit 2; }
	$(SANY) $(MOD).tla

clean:
	rm -rf states_* *.log

.PHONY: all safety async termination check check-term tlc parse clean
