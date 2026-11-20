Fixed Point Law selection: local reproducible Lean source snapshot
Date: 2026-10-21

SCOPE AND PROVENANCE
This snapshot captures the working-tree Lean sources used by the selection
certificate in ConstructedCandidateExclusion.lean, including the generalized
real homogeneous degree obstruction. It includes all 399 Drk modules, all
391 check modules, the root module, and the existing axiom-audit runner.
The Lean files have not been rewritten for this archive.

This is a local, content-addressed source snapshot. It is not a published
release, DOI, or claim that the dirty working tree equals its parent Git
commit. verification/provenance.json records that parent only for provenance.
The archive digest identifies this exact source content independently of Git.

PINNED ENVIRONMENT
Lean: leanprover/lean4:v4.29.1
mathlib: 5e932f97dd25535344f80f9dd8da3aab83df0fe6 (v4.29.1)
All remaining external revisions: lake-manifest.json
Prerequisites: Python 3, Git, elan/Lean tooling, and network access for the
pinned dependencies. The existing audit runner supports macOS/Linux (fcntl).
No .lake artifacts or external dependency sources are bundled.

REPRODUCTION FROM THE EXTRACTED source DIRECTORY
1. Confirm the archive SHA-256 against the adjacent SHA256SUMS before extraction.
2. Confirm the source manifest:
     python3 scripts/verify_snapshot.py
3. Fetch the dependencies pinned by the manifest and mathlib's matching cache:
     lake exe cache get
   Keep lake-manifest.json unchanged; do not run lake update.
4. Build and audit the eight selection checks:
     python3 scripts/check_selection_snapshot.py --fresh --jobs 4
   This invokes Lake on the actual imported sources, checks 70 theorem axiom
   reports, and fails on warnings, sorryAx, or dependencies outside
   Classical.choice, Quot.sound, and propext. It writes its execution evidence
   under .lake/check-audit/. All eight check targets and their local transitive
   imports are included. --fresh rebuilds the check modules; after clean
   extraction, no local project build cache is present.
5. Optional broader Lean verification of every included module and check:
     lake build
     python3 scripts/check_lean_axioms.py --fresh --jobs 4
   This is the Lean portion of repository verification. Auxiliary numerical
   diagnostics and the full repository Makefile are not packaged here.
6. Recheck the archived input hashes:
     python3 scripts/verify_snapshot.py

PRIMARY CERTIFICATES
Drk.FPL.ConstructedCandidateExclusion.compact_four_family_certificate
Drk.FPL.ConstructedSelection.unit_trace_admission_iff_dimension_two
Drk.FPL.ConstructedUniqueness.rule_eq_actual
Drk.FPL.ConstructedUniqueness.histories_unique
Drk.FPL.RealHomogeneousPowerReturn.dimension_degree_admitted_empty

The theorem types delimit the compared kernel-and-return families. The archive
makes those types inspectable; its checksum does not strengthen their scope.

EXECUTION EVIDENCE INCLUDED
verification/selection-incremental-audit.json records an eight-target audit
performed in the working checkout on 2026-10-21: all 70 reports passed using
Lake's existing cache (zero newly compiled checks, eight cached checks).
verification/selection-incremental-audit.log records the corresponding output.
The same source files were copied verbatim into this snapshot and all local
imports were checked for inclusion.

verification/prior-full-verification.json and prior-full-check.log preserve the
preceding full make check run: 391 targets, 3718 axiom reports, with two checks
compiled and 389 reused. This historical record also contains the manuscript
hash at that time; later manuscript revisions do not alter this proof source.
These records are evidence of the stated runs, not a fresh isolated build of
the extracted archive. Running the commands above produces that independent
reproduction.

CONTENT IDENTITY
SOURCE_SHA256SUMS contains SHA-256 hashes of every archived input except itself.
The SHA-256 of that manifest is the source snapshot ID. The adjacent outer
snapshot.json and SHA256SUMS give both that ID and the compressed archive hash.
The archive is built deterministically with sorted paths, normalized ownership,
and zero timestamps. Do not modify the archive in place: any revision gets a
new content ID and archive filename.
