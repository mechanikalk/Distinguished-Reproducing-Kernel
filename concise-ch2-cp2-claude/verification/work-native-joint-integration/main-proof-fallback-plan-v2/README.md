# Primary-only proof build revision

This separately reviewed revision compiles every one of the 121 installed owned modules using strict Lean `-o` only. It requests neither editor-reference output (`-i`) nor native C/bitcode (`-c`/`-b`). The 109 existing project dependencies still require a terminal successful Lake baseline first. All sources and declaration names remain unchanged.

The preserved full-Lake attempt and subsequent `-o/-i` attempt both produced the large literal's primary proof artifact but did not finish editor-reference output. `diagnosis-correction.json` records the observations and the pinned frontend write order. A C-generation bottleneck was not established.

The proposed command, only after root review and adoption receipts exist, is:

```sh
python3 /Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-integration/main-proof-fallback-plan-v2/run_proof_build.py \
  --review /Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-integration/main-proof-fallback-plan-v2/root-review.json \
  --adoption /Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-integration/main-proof-fallback-plan-v2/adoption.json
```

The review schema remains `{status: "passed", unresolved: [], reviewed_files: {absolute_path: sha256}}`. Adoption uses status `adopted-proof-only-after-owned-stops`, binds the new plan and review, and includes the prior failed full-Lake and `-o/-i` receipt hashes plus explicit stopped/quiescent gates for both executions. `termination.json` records the exact owned compiler stop.

The new output root is `main-application/main-proof-build-no-ilean`. Existing owned primary, sidecar and Lake-trace locations are archived before removal. Every stage compiles to a fresh temporary directory; its primary is required, and all four sidecar locations are checked for actual presence/absence and hashes. Only actually emitted sidecars are published. A sidecar absent from the fresh compiler output must remain absent in the main copy.

The receipt status is `direct-proof-artifact-build-passed`, mode `direct-lean-olean-only`, with `editor_info_requested: false`, `native_c_requested: false`, and `full_lake_build_success: false`. The receipt includes all 121 strict compiler results and exact fresh/published locations. It does not replace or reclassify either unsuccessful earlier attempt. Independent audit must use the separately reviewed proof-only contract.
