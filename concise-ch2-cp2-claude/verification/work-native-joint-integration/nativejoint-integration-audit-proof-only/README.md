# Separate NativeJoint direct-proof-artifact audit

This is the proof-only execution contract for the initial eleven frozen packages: 119 flat modules plus `NativeJoint` and `NativeJointRaw`, installed in the separate copied project under `Joint`. It is independent of the unchanged Concise166 audit. Later halving and incidence packages are outside this integration cohort.

The earlier Lake-only v2 directory is preserved unchanged. `v2-origin.json` binds its files and independent review; the separately reviewed -o/-i v3 contract is also preserved and bound by `v3-origin.json`; that review is provenance, not authority to run this new contract. The probe, complete Lean collector and frozen provenance catalog remain byte-identical to v2. Only build-receipt validation and the explicit build-mode reporting change.

The full NativeJoint Lake/C attempt was unsuccessful and remains separately recorded. This contract instead requires all 121 installed sources to compile successfully through strict direct Lean `-o` commands without editor metadata or native-C output, with fresh proof artifacts published into the main copied project's artifact tree. It never claims a successful full Lake or native-C build. The existing 109 project dependencies require their own successful baseline Lake receipt; external Mathlib/package and toolchain artifacts are reused with explicit bindings.

## Preparation and execution gates

`python3 run.py --check-plan` verifies preparation without running Lean. Actual collection requires a separate independent review binding the plan, both collectors, `common.py`, `receipt_direct.py`, runner, verifier, provenance catalog and preparation inputs. Root adoption of the distinct build contract and the successful direct-build receipt are additional requirements.

After those gates only:

```sh
python3 run.py --execute \
  --review /absolute/path/to/independent-proof-only-plan-review.json \
  --receipt /Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-integration/main-application/main-proof-build-no-ilean/result.json \
  --attempt main-direct-1
```

Each attempt creates a fresh directory; no prior attempt is overwritten. The audit never installs or builds project modules, invokes Lake, alters the main project, or touches the original v2 development.

`receipt_direct.py` validates the concrete separately root-reviewed `main-proof-fallback-plan-v2` helper and its receipt. It requires:

- `status: direct-proof-artifact-build-passed`, `build_mode: direct-lean-olean-only`, exit zero, and explicit false `full_lake_build_success` , `native_c_requested`, and `editor_info_requested`.
- The unchanged installation receipt, successful 230-stage isolated source gate, exact 121 installed source hashes, exact 109 dependency source hashes, installed Lake configuration, and prior Concise/checker preservation pins.
- An exact root review of the fallback helper and plan; a separate adoption receipt attesting that its owned prior Lake execution and compiler children were stopped; the actual unsuccessful prior Lake receipt and historical input pins; the separately stopped unsuccessful -o/-i attempt, its receipt and historical stage evidence.
- A successful baseline build of exactly the 109 dependencies, matching current main primary artifacts, all 545 primary/sidecar locations, and successful nonsynthetic trace files.
- The archive of all 726 old owned primary/sidecar/trace locations. Present archived files must retain their original hashes; old owned traces must remain absent.
- Exactly 121 distinct successful direct compiler stages in the reviewed topological order. Each exact -o-only command must compile its unchanged installed source to its fresh stage directory, with exact source snapshot, inputs, dependency-resolution output, compiler result and log bindings. Every owned direct dependency must already have been freshly published.
- For each stage, the fresh primary and all four sidecar locations must exactly match its published main cohort, including absent locations. The primary must exist. Each of the four sidecars is optional and must match its actual fresh emitted or absent state, including `.ilean`; no absent sidecar is replaced with an old one. All 121 main primary artifacts, all 484 owned sidecar locations, and every emitted fresh output remain hash/presence bound.
- Every recorded build input and external file pin is rehashed and carried into audit inputs. Source and project artifact paths must physically remain in their copied main trees; candidate/J/old verification artifacts cannot enter executable import roots.

The runner clears inherited Lean path variables and supplies only validated main/package/toolchain roots. Actual project import resolution is checked for all 230 project modules before probing. The probe then supplies the exact transitive import forest; all actual primaries, available sources, and four sidecar locations are bound before the collector and checked afterward. Build publication/dependency/trace absence conditions also remain active through the final gate.

## Declaration and provenance checks

The collector covers every declaration owned by all 121 modules, including generated helpers and the zero-owner umbrellas. It records full type/body references, inductive-constructor edges, complete graph nodes, type/body/universe fingerprints, and builtin/memoized axiom agreement for every owner. Progress is written every 512 owners. The probe is bounded to 120 seconds and the collector to 1,200 seconds; failures are preserved without an automatic retry loop.

The independent Python gate checks complete union edges, no missing nodes, ownership, all builtin/memo/independent axiom sets, actual imports and sidecars. It compares twelve frozen audit baselines across eleven packages: complete available graph rows, available ownership inventories and expression fingerprints, axiom closures, and explicit historical supplier routes. Coverage gaps are reported; mismatches fail rather than being silently relaxed.

The raw source closure comprises 99 project modules including `NativeJointRaw`, with only `Init` as an external direct import. Its declaration closures exclude Mathlib/Drk; quotient laws can still retain the Lean axioms measured by the audit. Semantic and membership routes retain explicit complex interpretation, source admission and measured historical Drk suppliers. This audit makes no axiomatic-free foundation or full mathematical-goal completion claim.
