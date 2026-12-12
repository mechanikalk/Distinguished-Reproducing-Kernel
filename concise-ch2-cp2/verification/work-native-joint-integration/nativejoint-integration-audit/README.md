# Main NativeJoint integration audit

Prepared only. No main-copy module has been installed, built, or audited by these helpers. They write only below this directory. The existing 166-source Concise audit is unchanged.

The exact scope is the initial eleven frozen packages: 119 flat NativeJoint modules plus the NativeJoint and NativeJointRaw umbrellas, installed under `R/Joint`. Later halving and incidence packages are outside this cohort. `plan.json` binds the application plan and import manifest; `provenance-catalog.json` selects the authoritative current frozen audit for each package rather than obsolete attempts. The scalar-reconstruction package additionally contributes its original four-module audit, giving twelve selected audit baselines across eleven frozen packages.

## Execution gates

`python3 run.py --check-plan` reads and verifies preparation only. This check passes and does not run Lean.

Only after installation and the actual main-copy Lake build:

```
python3 run.py --execute \
  --review /absolute/path/to/independent-plan-review.json \
  --receipt /Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-integration/main-application/main-lake-build/result.json \
  --attempt main-1
```

The review must bind the exact plan, two collectors, runner/common/verifier, provenance catalog and preparation inputs via `reviewed_files`, with no unresolved findings. Each attempt uses a new output directory and never overwrites a prior attempt.

Installation receipt `main-application/result.json` must record a successful status, `approved_plan_sha256`, and `fresh_build_gate_sha256`. The final isolated build gate must be `fresh-project-source-build-passed`, all 230 stages, with the reviewed candidate source identity and no prior project artifact fallback. This gate does not replace the actual main Lake build.

The main Lake receipt must contain:

- `status: passed`, `exit_code: 0`, `cwd: R`, absolute Lake `command` containing `build` and `NativeJoint`, and `owned_module_count: 121`.
- `source_files` mapping all 121 installed absolute source paths to their hashes.
- `owned_artifacts` with exactly 121 `{module, source, source_sha256, artifact, artifact_sha256}` rows, where every artifact is under `R/.lake/build/lib/lean`.
- `import_sidecars` with exactly four locations per owned module: `.olean.private`, `.olean.server`, `.ilean`, `.ir`, as `{module,path,exists,sha256?}`.
- Actual copied-project `LEAN_PATH`, `inputs_sha256`, `output_log_sha256`, optional absolute `output_log` (otherwise sibling `output.log`), and `all_bound_files_unchanged: true`.

The runner rehashes and carries the actual main build inputs file map, revalidates recorded sidecar absences when present, and validates these fields and the installed Lake configuration, every existing Concise/checker preservation pin, all project dependency source hashes and all project import resolutions before probing. It clears inherited `LEAN_PATH`, `LEAN_SRC_PATH` and `LEAN_SYSROOT`, then supplies only the receipt's validated main/package roots and the exact manual toolchain. Verification folders, candidate artifacts, old J artifacts, and project modules shadowed by package artifacts are rejected. Installed sources and project primary/sidecar files must physically resolve inside their own main-copy trees, so symlinks to old verification/candidate artifacts are also rejected. No Lake build or prerequisite rebuild is invoked by the audit runner.

## Collection and independent verification

`Probe.lean` imports all 121 planned modules and lists the exact transitive imports. Before the actual collector, their primary artifacts, available sources and four sidecar locations are hashed; presence and absence are rechecked afterward. Main project imports must resolve to the actual main Lake build tree. Copied external Mathlib/package and toolchain artifacts are reused and explicitly bound, not described as freshly rebuilt.

`Audit.lean` inventories every declaration owned by the planned module set, including generated helpers and zero-owner umbrellas. It records full type and body references, inductive-constructor edges, exact transitive graph nodes, expression fingerprints and builtin/memoized axiom agreement for every owner. Progress is written every 512 owners to avoid quadratic output for the roughly 37,000 compositional declarations. The probe has a 120-second limit and the full collector a 1,200-second limit. Failure/timeout evidence remains in its attempt directory; no automatic retry loop is present.

`verify.py` independently checks all edges and missing nodes and computes every owner's axiom closure by reverse propagation. It verifies the raw source closure (99 project modules including its umbrella, only Init external direct imports) and excludes Mathlib/Drk from raw declaration dependency closures. This does not assert all raw theorem axiom sets are empty: quotient algebra retains its measured Lean axioms.

For each selected frozen package, it compares complete reachable dependency rows by unchanged module/constant names, complete owned inventories where that module had an earlier owned audit, recorded type/body fingerprints, axiom sets, and explicit supplier-route predicates. It reports graph/fingerprint coverage gaps rather than inventing earlier evidence. New broad ownership coverage is audited independently even where no previous owned fingerprint exists. A provenance mismatch fails verification and requires inspection; it is never silently accepted or repaired by changing compiled inputs.

The summary preserves semantic complex interpretations, original admission and source-history theorem contexts. A passing integration audit is not a claim that these mathematical premises, Lean's foundations, or the field bootstrap have been eliminated.
