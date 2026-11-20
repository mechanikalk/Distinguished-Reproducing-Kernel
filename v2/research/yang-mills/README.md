# Yang--Mills from the existing DRK development

Independent v2 research module, started 26 October 2026 and located at
`v2/research/yang-mills` since 27 October 2026. All Yang--Mills development,
manuscripts, outputs, dependency caches and verification records live here.
The current route follows
the native compact rate's minimum **1/2**, as proposed by the author. It imports
the existing construction and extends its proofs; it does not edit the active
DRK or Hilbert--Polya directories.

- [Research paper](paper/main.tex) and [PDF](output/pdf/yang-mills-revised.pdf).
- [Paper review and obligations](docs/review.md).
- [Existing theorem paths and reuse decisions](docs/reuse-map.md).
- [Source provenance](docs/source-manifest.json).
- [New rate proofs](YangMills/NativeRateGap.lean) and
  [supporting radial proofs](YangMills/NativeRadialGap.lean).
- [Verification result](verification/result.json).
- [Premise audit](docs/premise-audit.md), [elaborated types and dependencies](verification/premises.json),
  and [typed contracts](checks/NoPremiseContracts.lean).

The imported native operator A has spectrum 1/2, 1, 3/2, 2 on the four radial
degree-projection symbols of the actual ten-section compact cubic carrier.
The new results prove A >= (1/2) I in its original rank metric, and a sharp
gap 1/2 for A - (1/2) I on the complement of the constant radial mode.
Both bounds are attained. The existing Casimir C = 4 A^2 - I has sharp gap
3 on that same complement. These are finite native operator theorems.

The physical time-generator identification, full carrier extension and
four-dimensional quantum Yang--Mills construction remain open. Neither the
minimum 1/2 nor the finite gap is presented as a completed Yang--Mills mass-gap
proof. See the manuscript for the exact next bridge.

## Reproduce

```sh
cd /Users/socrates/projects/physics/fpl/v2/research/yang-mills
make check
make pdf
```

Lean 4.29.1 and mathlib v4.29.1 are pinned. The source snapshot comes from
`v2/research/hilbert-polya`: the reviewed, reduced v2 DRK selection baseline
and its Hilbert--Polya research modules. It is not the legacy pre-v2 Lean tree.
Lake's Drk and HilbertPolya libraries read that snapshot; YangMills contains
only new downstream results. The manifest hashes every imported source.
The build verifies that every imported Lean source has v2 provenance and
that the configured project sources, dependency caches and Lean library paths
stay inside this module.
The installed Lean standard library is read-only compiler input. The comparison with
the current v2 supplier is recorded separately in verification/result.json;
future supplier changes do not silently change the frozen proof baseline.

The premise audit checks more than kernel axioms. It records theorem arguments
and structure fields, traverses the full checked proof dependency graph, and
checks complete expected types. A reviewed contract pins the downstream
mathematical sources, exposed signatures and project dependencies. Changing
that contract requires reviewing the altered mathematics and definitions;
it must not be regenerated simply to clear a failed check.

The core raw floor has no proof argument; the excitation and Casimir gaps
require exactly trace zero. The matching, admitted-state, and endpoint-zero
hypotheses in auxiliary results are explicit and are not consumed by those
core bounds. The concrete imported matrices are construction choices whose
physical identification remains open. See the premise audit for the full
inventory, including the stronger metric-provenance bridge still to formalize.

The upstream weighted eigenbasis supplies trace zero on the entire excited
radial sector. `YangMills.UpstreamTraceZero` exposes that supplier and proves
that its three mode coefficients parametrize exactly the trace-zero space.
Its excitation and Casimir gap theorems take only those coefficients, with
no separate trace-zero hypothesis. The generic inequalities retain their
domain condition for arbitrary radial vectors.

The initial dependency/build caches were copied with macOS copy-on-write
clones, not symlinks or hard links. Subsequent writes stay in this project's
.lake directory. The caches are disposable: a clean setup can restore the
pinned packages with Lake and the mathlib cache. There is no live dependency
on the writable state of the original projects.

Validation after relocation on 27 October 2026 passed: 47 transitive theorem
axiom reports, including
23 new theorems, and 133 imported-file hashes. Only the standard axioms
propext, Classical.choice and Quot.sound occur. The revised PDF is seven
pages; both TeX compilers succeeded and every rendered page was inspected.
See verification/result.json, verification/relocation.json and
verification/pdf-review.json for evidence.

The subsequent premise audit on 27 October passed all 47 elaborated theorem
type checks and 16 typed contracts, traversing 37,648 checked constants.
No loaded project axioms were found. The mathematical proof files and frozen
supplier were unchanged; see docs/premise-audit.md and verification/premises.json.

On 28 October the upstream trace connection added six derived results.
The complete check passed 53 theorem audits and 21 typed contracts. The
original 23 theorem interfaces and dependencies remain unchanged. The paper
now includes the exact excited-sector parametrization and its supplied trace
balance; both compilers and visual review of all seven pages passed.

