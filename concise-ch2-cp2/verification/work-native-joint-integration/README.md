This is an isolated integration candidate for the completed joint-specification and operator work. It does not change the main 166-source Concise library or the original development.

The candidate contains 119 unchanged flat native modules under `candidate/Joint`, together with their 23 Concise and 86 Drk source dependencies. Existing module and declaration names are preserved. The source collector rehashed all 2,117 files in the eleven completed package manifests and found no shared source or artifact conflicts.

Use `import NativeJointRaw` for the checked joint/operator/reflection codes and generated operator algebra. Its project-source import closure has only `Init` as an external import and contains no Mathlib or Drk modules. The quotient algebra still uses the quotient principles recorded by its existing audits; this umbrella makes no blanket axiom-free claim.

Use `import NativeJoint` to include the exact semantic bridges, fixed solution membership, and completed diagnostics. These theorems retain their explicit interpretation and source assumptions. The incoming member-scalar bridge and field analysis are deliberately outside this initial candidate.

Both umbrellas passed strict Lean compilation against the merged, read-only, previously audited artifact cohort. The candidate Lake configuration passed after loading the toolchain's Lake plugin. The initial plain-Lean configuration attempt is preserved: its failure concerned uninitialized Lake DSL elaborators and required no source change.

These checks establish import compatibility, not a fresh-source rebuild of the mathematics. All 86 copied Drk sources match the original source snapshot; 25 of them were not separately source-pinned by the selected audit context. The snapshot establishes source identity, while fresh compilation must establish their current source-to-artifact correspondence.

`build-plan.json` contains the ordered commands for a fresh 230-stage project build using candidate-owned outputs and pinned external toolchain/package artifacts. It has not been executed. A separate future Lake build can populate this candidate's own dependency directories from the copied lockfile and run `lake --rehash --wfail build NativeJoint`; `lake --rehash --wfail build +NativeJointRaw` selects the raw module. Neither command has been run here, and no main cache or package directory is linked for writable reuse.

Before main integration, review the candidate, complete the fresh-source build, and define the NativeJoint audit contract separately from the sealed Concise checker. The proposed main change would add the 119 flat sources and two umbrellas under `Joint`, then append the reviewed `lean_lib NativeJoint` declaration. None of the 109 copied Concise/Drk dependency sources requires replacement because each matches the main copy.

The compact authority is `summary.json`; source origins and exact copied hashes are in `import-manifest.json`, additional Drk snapshot pins in `source-snapshot-binding.json`, and main preservation pins in `main-preservation.json`. `compatibility` contains the successful umbrella steps and the preserved initial configuration failure; `lake-config-2` contains the successful unchanged-configuration retry. Artifact links there are read-only import conveniences, not source artifacts for a release.
