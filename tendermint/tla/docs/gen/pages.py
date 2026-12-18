"""The pages that the generator makes. Each page shows the results that one root theorem reaches.

root: the root theorem, as "Module::Name". out: the file in tendermint/tla/docs.
title: the title of the page. content: the module with the hand-written backbone, roles and descriptions.
"""
PAGES = {
    "termination": dict(root="TendermintPartialSyncTermination::TerminationThm", out="termination-dag.html",
                        title="Termination proof", content="content"),
    "agreement": dict(root="TendermintPartialSyncRefinement::AgreementInv", out="agreement-dag.html",
                      title="Agreement proof", content="content_agreement"),
}
