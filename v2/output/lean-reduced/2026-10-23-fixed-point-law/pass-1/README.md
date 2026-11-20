# Reduced Lean support for the Compact-Dual Realization paper

This package contains the Lean support for the October 23, 2026 working version
of *A Compact-Dual Realization of the Distinguished Reproducing Kernel*.
The original research sources and manuscript are unchanged.

## What was retained

| Item | Original snapshot | Reduced copy |
| --- | ---: | ---: |
| Project modules under `Drk/` | 399 | 141 |
| Check modules | 391 | 1 |
| Umbrella entry points | 1 | 1 |

The focused check audits 38 declaration roots from 20 direct modules, including
all 13 declarations listed in the manuscript's formalization table. Their
dependencies support the family exclusions, complex dimension selection,
generated carrier, successor identification and uniqueness, recursive return,
compact cubic section space, covariance, label Hamiltonian, and kernel phase
coefficient.

Six copied modules were trimmed to remove alternative research branches while
keeping the retained statements and proof bodies unchanged. The remaining
files are the exact project-local import closure. Helper declarations inside
required modules remain; this is a module reduction, not a claim of the
smallest possible proof term. No mathematical assumptions were added.

## Start here

- [`source/README.md`](source/README.md): pinned toolchain, coverage, and rebuild commands.
- [`source/paper-claims.json`](source/paper-claims.json): manuscript-to-declaration map.
- [`source/checks/PaperChecks.lean`](source/checks/PaperChecks.lean): the 38 axiom checks.
- [`TRIMMING.md`](TRIMMING.md): the copy-only reductions.
- [`original-to-reduced.patch`](original-to-reduced.patch): changes to retained original files.
- [`declaration-preservation.json`](declaration-preservation.json): verbatim proof preservation checks.
- [`reduction.json`](reduction.json): retained modules, removed files, and import closure.
- [`provenance.json`](provenance.json): manuscript hash, source commit, and snapshot provenance.

The source README and claim map distinguish the retained Lean results from the
metric, curvature, volume, and full section-Hamiltonian calculations developed
analytically in the manuscript. The reduction preserves the scope and
hypotheses of the original Lean statements.

## Build and integrity checks

Validation passed on October 23, 2026: all 141 retained `Drk/` modules, the
umbrella entry point, and the check module compiled from fresh project-local
sources. All 38 axiom reports passed using only the three standard axioms below.
The original 797 captured files and the manuscript were rechecked unchanged.
See [`verification/summary.json`](verification/summary.json) and
[`verification/lake-build.log`](verification/lake-build.log).

From a clean extraction:

```sh
cd source
python3 scripts/verify_sources.py
lake exe cache get
python3 scripts/check_paper.py --fresh --jobs 4
```

Keep `lake-manifest.json` unchanged. The audit allows only `Classical.choice`,
`Quot.sound`, and `propext`; warnings, missing reports, `sorryAx`, and other
axiom dependencies fail. A clean extraction contains no project build
artifacts, so its first build elaborates every retained local module.

The validation record and build log are in `verification/`. External mathlib
dependency caches are reused; the original project's compiled Lean modules
are not used.

## Deliverables

`fixed-point-law-lean-reduced.tar.gz` is the portable source package, with its
supporting documentation and verification records. It excludes `.lake/`,
third-party dependency caches, and Python bytecode. `paper-support-lean.txt`
contains the same 141 project modules as one dependency-aware text export.

The separate `original-lean-source.tar.gz` preserves all 797 files captured
before reduction, including working-tree changes. Its checksums are recorded
in `original-source-manifest.json`. This original backup remains beside the
reduced package rather than inside it.
