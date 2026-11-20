# Lean support for the Compact-Dual Realization paper

This is the fourth audited reduction of the Lean support for
*A Compact-Dual Realization of the Distinguished Reproducing Kernel*.
All reductions apply to the separate `source/` copy. The original research
tree and manuscript are unchanged.

## Reduction

| Item | Original snapshot | First pass | Final copy |
| --- | ---: | ---: | ---: |
| Project modules under `Drk/` | 399 | 141 | 54 |
| Lines in those modules | 72,056 | 28,711 | 5,304 |
| Check modules | 391 | 1 | 1 |
| Paper declaration roots checked | — | 38 | 38 |

Every retained project module contributes to the compiled types or proofs of
the same 38 paper results. The final source contains 433 explicit declarations:
427 compiled dependencies and six documented elaboration helpers. No unused
convenience wrappers or unclassified declarations remain.

The fourth pass consolidates repeated state equality, norm preservation,
inverse section transport, and pair-block action proofs. Helpers are shared
and existing general lemmas replace repeated special cases. The 38 paper
statements and all original structure fields are preserved; no mathematical
assumptions are added. The declaration audit distinguishes unchanged source
blocks from these explicit proof refactorings.

The third pass reduced the entry point from 20 imports to four and replaced
five broad tactic imports with one specific tactic import. Its transitive
Mathlib import closure fell from 3,005 to 2,337 modules (668 fewer), with the pinned
Mathlib version unchanged.

This is a dependency slice of the existing proofs. It is not a claim that no
shorter equivalent proof could be written.

The fourth pass removes four duplicate declarations and 39 lines, leaving
54 project modules and 5,304 lines. All paper check roots remain unchanged.

## Start here

- [`source/README.md`](source/README.md): toolchain, coverage, and rebuild commands.
- [`source/paper-claims.json`](source/paper-claims.json): manuscript-to-declaration map.
- [`source/checks/PaperChecks.lean`](source/checks/PaperChecks.lean): the 38 axiom checks.
- [`TRIMMING.md`](TRIMMING.md): reduction method, removed branches, and import repairs.
- [`declaration-preservation.json`](declaration-preservation.json): audit of all 433 declarations and their recorded refactorings.
- [`reduction.json`](reduction.json): final module/import closure and removed files.
- [`original-to-reduced.patch`](original-to-reduced.patch): retained-file changes.
- [`provenance.json`](provenance.json): original source and manuscript hashes.
- [`verification/summary.json`](verification/summary.json): build and integrity results.

The roots include all 13 declarations in the manuscript's formalization table,
plus the supporting recursive, covariance, compact cubic, and Hamiltonian
endpoints. The source README and claim map distinguish these Lean results from
the metric, curvature, volume, and full section-Hamiltonian calculations
presented analytically in the manuscript. The original theorem scopes and
hypotheses are preserved.

## Reproduce

From a clean extraction:

```sh
cd source
python3 scripts/verify_sources.py
lake exe cache get
python3 scripts/check_paper.py --fresh --jobs 4
```

Keep `lake-manifest.json` unchanged. The audit accepts only `Classical.choice`,
`Quot.sound`, and `propext`; warnings, missing reports, `sorryAx`, and other axiom
dependencies fail. The source archive contains no `.lake/` artifacts, so its
first build elaborates every retained project module. External dependency
caches may be reused, but the original project's compiled modules are not used.

## Files

`fixed-point-law-lean-reduced.tar.gz` is the portable reduced source package,
including documentation and verification records. `paper-support-lean.txt`
exports the same 54 project modules with their local dependencies.

The original 797-file snapshot is preserved separately in
`original-lean-source.tar.gz`. The first three reduced packages and their
audit records remain in `pass-1/`, `pass-2/`, and `pass-3/`. These backups stay
beside the final archive rather than being bundled into it.
