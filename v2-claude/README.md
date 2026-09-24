# DRK / FPL v2

A small, paper-first restart: establish DRK, then extend the checked foundation
through FPL, the algebraic calculus, and thermodynamics. Imported manuscripts
are evidence to examine; their claims are not automatically Lean premises.

| Starting source | Selected version | Intake |
| --- | --- | --- |
| [DRK](papers/distinguished-reproducing-kernel/README.md) | September 11, 2026 proposed revision, 9 pages; latest working DRK in fpl | Active first paper |
| [Logicality](papers/logicality/README.md) | Published June 15, 2026, 12 pages | Conceptual foundation; formal bridge pending |
| [No Free Parameters](papers/no-free-parameters/README.md) | Published v6, June 8, 2026, 12 pages | C7 included; conditional dimension theorem checked |
| [Algebraic folder](algebraic/IMPORT.md) | Snapshot of fpl/algebraic, including CH², CP², compact-dual work and historical Lean | Reference library |
| [Thermodynamics](papers/thermodynamics/README.md) | Published v2, April 18, 2026, 17 pages | Queued |

Zenodo's latest-version endpoints and PDF checksums were verified on September
18, 2026. Sources and original paths are pinned in
[the manifest](docs/source-manifest.json); [provenance](docs/reference-set.md)
distinguishes published PDFs, local drafts, and reconstructed TeX.

## Organization

```text
papers/<paper>/     pdf/, tex/, claims.md, lean.md, README.md
algebraic/         preserved independent geometry work; outside the DRK build
Drk/Papers/        new Lean sources
Drk.lean           new DRK foundation and FPL candidate-test lemmas
docs/              source manifest, roadmap, audit, and formalization rules
checks/            proof dependency and structural boundary checks
scripts/           source integrity verification
```

## Current Lean scope

Restructured September 23, 2026; see [the restructure note](docs/lean-restructure-2026-09-23.md)
and [the review behind it](docs/lean-review-claude-2026-09-23.md). The
previous development is preserved unchanged in the sibling `v2` folder.

The build proves the paper's **downstream half** as one conditional theorem
and states its **upstream half** as named open obligations:

- `Drk.FPL.ReturnRealization`: a skew generator `Q`, a two-term transport
  `aI + bQ` (`b ≠ 0`) returning the kernel exactly, and a state with nonzero
  response. From these fields alone: the frequency `ω`, `Q² = −ω²`,
  `a² + ω²b² = 1`, zero kernel defect, `ℝ[Q] ≅ ℂ`, the Euler half-return
  `exp((π/ω)Q) + 1 = 0`, the positive full return, and the inverse identity
  `x = 2a·Tx − T(Tx)`. `alongOrbit` supplies the realization at every produced
  state of an actual reproductive history.
- `ReturnRealization.fpl_conditional`: if the boundary response is the complex
  line through the response seed (C7) and has complex dimension `n − 1` (the
  CR count), then `n = 2`.
- `Drk.FPL.ClosedHistory`: the conjunction on one history (exact return,
  renewed admission, C7 on the produced line) with no form of the return
  assumed. `T u = λ u`, `|λ| = 1`, `Tⁿ u = λⁿ u`, and `λ = −1` from two-step
  closure are theorems: the Euler identity is the history closing in two
  returns. `Drk.FPL.Covariance`: well-posedness as covariance with the
  presentation equivalences; Schur gives a scalar return, exact return a
  unit phase. `Drk.FPL.KernelBoundaryResponse` (ported from `v2`): C7
  computed on the Bergman chart, true in `ℂ²`, false in `ℂ³`.
  `Drk.FPL.ChartDimension`: the count `n − 1` computed as the horizontal
  dimension of the ball chart. `Drk.FPL.GeneratedResponse`: C7 on the
  produced line proved from generated admission (the phase orbit is the
  admitted domain; its variations span `ℂ·u`); `selection_on_chart` gives
  `n = 2` on the ball chart with no C7 and no count hypothesis. `Drk.FPL.Classification`: C6 in full (no angular invariants) gives
  irreducibility and constant holomorphic sectional curvature, homogeneity
  is proved from generated admission, curvature equivariance is derived from
  kernel preservation, and `complexHyperbolicPlane_of_closure` reaches the
  defining characterization of `CH²` with nothing cited; `selection_of_jet`
  gives `dim H = 2` on any state space with nonzero first-order response.
- `Drk.FPL.OpenObligations`: C5/C6 at the return level. `phase_invariant`
  (`∃ ω > 0, Q² = −ω²·1 ∧ a² + ω²b² = 1`) is a theorem of the realization;
  `CanonicalAbsorber` (the phase generators span one real line) is refuted
  by any two non-commuting generators, which is how `ℍ` and `𝕆` fail;
  `phase_algebra_finrank` is field selection (`ℝ[Q] ≅ ℂ`).
  `fixed_point_law` and `fixed_point_law_twoTerm` state the law with every
  unproved step a named hypothesis. C3 intrinsic generation, the CR count,
  C7, and CH² existence are not derived anywhere in the build.

The DRK structural layer (`Closure`, `History`), the analytic interface
(`Analytic`, `KernelRepresentation`, `FixedMeasure`), kernel transport
(`KernelTransport`, `ReturnInvariant`, `PhaseResponse`), and the whole-state
recursion calculus (`WholeStateResponse`, `ReturnBalance`,
`RecursiveResponse`, `ProducedResponse`) are unchanged in content. The
`ResponseGap` model is kept as a regression test showing that the analytic
conjunction does not imply whole-chart cyclicity.

This is an independent Lake package using Lean 4.29.1 and pinned mathlib
v4.29.1. No old `Drk` modules or algebraic proofs are imported.

```sh
cd /Users/socrates/projects/physics/fpl/v2-claude
make check
```

## Research direction

The FPL target starts from **the DRK datum**. At the author's latest direction,
**C7 is included in the active selection assumptions** alongside the requirements
recorded as C1–C6. Lean checks that exhaustion, a complex one-dimensional
absorber and the response count n−1 imply n=2. The
[active C7 selection note](papers/no-free-parameters/c7-selection.md) states
the assumptions and distinguishes this conditional dimension result from
full DRK existence and uniqueness. The latest
[response target](papers/no-free-parameters/joint-response-requirements.md)
treats C5–C7 as joint necessary consequences to derive from the datum;
the proposed horizontal–phase balance remains to be established.

The [first concrete joint test](papers/no-free-parameters/joint-test.md)
checks auxiliary ball-family calculations across dimensions. Its ordinary
Bergman pairing is not non-projective DRK reproduction and does not certify
C2 for a whole-state action. Its trial fails joint generation as constructed:
the domain and normalized pairing were supplied independently. This is a
construction-audit finding, not a Lean theorem. These calculations do not
determine the selection strategy: the work is to combine the datum's requirements,
using concrete models only where their choices are justified by that argument.

Continue with the [roadmap](docs/roadmap.md) and
[issue ledger](docs/issues.md). Paper claim tables distinguish definitions,
conditional proofs, open bridges, disputed premises, and physical interpretation.
The [verification report](docs/verification.md) records the completed checks.
