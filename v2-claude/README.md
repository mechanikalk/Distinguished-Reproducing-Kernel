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
  renewed admission, a line as the admitted response) gives `T u = λ u`,
  `|λ| = 1`, `Tⁿ u = λⁿ u`, and `λ = −1` from two-step closure.
  `Drk.FPL.Covariance`: well-posedness as covariance; Schur gives a scalar
  return. `Drk.FPL.GeneratedResponse`: the phase channel's orbit is an
  admitted domain whose response at the seed is the phase line (C5, not C7);
  C5 forces content beyond `K`. `Drk.FPL.ChartDimension`: the horizontal
  subspace of any kernel has codimension one where the response is nonzero.
  `Drk.FPL.Classification`: with basepoint and horizontal subspace
  separated, C7 (a single horizontal line) with naturality and C6 gives
  `dim H = 2`; C7 is an input, not derivable from the rest. See
  [the review response](docs/review-response-2026-09-23.md).
  `Drk.FPL.CH2Model`: the proof worked backwards; `CH²` in its centered
  chart satisfies every clause in Lean, including the integral reproduction
  C4 (`c4`, from `Drk.FPL.BallReproduction`: `∫_{B²} K K dV = (π²/2) K`
  proved on `ℂ × ℂ` by Fubini, Beta integrals, and two dominated series
  exchanges); `CH³` fails C7. `Drk.FPL.BalancedTransport`: a conditional
  selection theorem; horizontal symmetry, the whole-space quadratic return,
  and tracelessness of the generator (no free overall phase) force `n = 2`.
  Tracelessness is an input: on `CH²` the traceless representative
  `diag(iκ, −iκ)` and the common phase `iκ·1` agree on the basepoint and
  differ only on the horizontal line, which the datum does not decide.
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
