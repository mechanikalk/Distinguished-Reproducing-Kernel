# Reviewed fallback proposal

This is a distinct proof-artifact build, not a successful full `lake build NativeJoint` or native-C build. It changes no Lean source or Lake configuration.

Execution is gated on a root review binding `plan.json` and `run_proof_build.py`, and a separately recorded adoption after the owned Lake process and its compiler children have stopped. The unsuccessful full-Lake result and logs remain evidence. No helper in this directory stops processes.

The proposed command, after those gates exist, is:

```sh
python3 /Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-integration/main-proof-fallback-plan/run_proof_build.py \
  --review /Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-integration/main-proof-fallback-plan/root-independent-review.json \
  --adoption /Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-integration/main-proof-fallback-plan/adoption.json
```

The review schema is `{status: "passed", unresolved: [], reviewed_files: {absolute_path: sha256}}`. The adoption schema is `{status: "adopted-after-owned-lake-stop", owned_lake_execution_stopped: true, no_owned_compiler_children: true, plan_sha256, review_sha256, prior_lake_result_sha256}` with additional termination evidence permitted and expected.

The runner first obtains a terminal successful Lake build/cache verification of exactly the 109 existing Concise/Drk dependencies. It records the actual main-copy primary artifacts, four sidecar locations, and successful Lake traces. Their unchanged source bytes are also bound to the already verified fresh 230-module source build.

It archives all existing 121 owned primary artifacts, four sidecar locations, and Lake traces before removing those locations. Every owned source is then compiled in topological order using strict Lean `-o` and `-i`, without `-c` or `-b`, into a fresh per-stage output directory. Before publication, actual direct project imports must be exactly the planned imports; every owned import must already have a successful fresh stage and resolve in the main copy. Each compiler-emitted primary and sidecar is copied and rehashed before publication. Sidecars absent from the fresh output remain absent in the main copy. Existing C files are not validation inputs, and the removed owned Lake traces force a later Lake build to revisit those targets.

All source, metadata, base-project, and already published owned artifact inputs are checked before and after each owned stage. External primary/sidecar files are fully rehashed before and after the entire run. This is the exact unchanged-input scope, not a claim that all external files are rehashed at every stage.

The receipt is `main-application/main-proof-build/result.json`, with status `direct-proof-artifact-build-passed`, build mode `direct-lean-no-c`, and `full_lake_build_success: false`. The independent integration audit must use its distinct reviewed direct-build contract; the original Lake-success gate cannot accept this receipt. There is no resume/skip of an old successful owned artifact: a successful receipt requires all 121 direct compiler exits. Every failed attempt retains its stage logs, source snapshots, temporary outputs, and the prior main-copy artifact archive.
