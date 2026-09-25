# Response to the September 23 review of `v2-claude`

The review found four substantive issues. All four are correct. This note
records what each one really meant, what was overclaimed, and what changed.

## 1. `TwoPointHomogeneous` was vacuous

The isotropy of a nonzero vector `u` fixes `u/‖u‖` and cannot send it to its
negative, so transitivity on all unit vectors was unsatisfiable, and every
theorem consuming it (`complexHyperbolicPlane_of_closure`, the bidisk
"contradiction") was vacuous. Cause: the basepoint and the response
directions were represented by the same vector.

Correction. `Classification` now separates a basepoint `p`, the kernel's
first-order response `r` there, and the horizontal subspace
`W = jetHorizontal r`. C6 is `TwoPointHomogeneousOn S p W`: the isotropy of
`p` is transitive on unit vectors of `W`. This is satisfiable; the check
file exhibits it on `ℂ²` at `p = e₀` with `W = ℂ·e₁` and the diagonal
isometries `diag(1, c)`.

## 2. The generated domain was chosen, and the line was mislabeled

The recursion `Tⁿu` with a scalar return acting on the kernel section alone
produces `{λⁿu}`; for the Euler case `{u, −u}`. The phase circle is not
produced by that recursion. The response of the phase circle at `u` is the
complex line through `u`, which in a chart is the radial and phase line
through the point: the paper's C5 line `L_R`, not the horizontal exhaustion
C7. Earlier passes called it "C7 proved" in the code, the Lean map, the
restructure note, the README and a commit message. That was wrong.

Correction. `GeneratedResponse` now says what it proves: the response of the
phase-saturated orbit is the phase line through the seed; the saturation is
the phase channel, an input of well-posedness. `kernelOnly_state_response_zero`
records that the kernel section alone has no response, and
`content_beyond_kernel_of_response` turns that into the datum's own
argument: a nonzero admitted variation (C5) cannot come from a curve confined
to the kernel-only orbit, so the response requirement forces content beyond
`K`, which is C1's proper carriage `K ⊊ Σ` as a consequence.

## 3. `hgen` was an input identifying unrelated objects

`selection_on_chart` and `selection_of_jet` equated the phase line through a
state with the horizontal subspace at another point. Both are deleted.

Correction. `dimension_two_of_single_channel` takes C7 on the right object:
the admitted horizontal response at `p` is one nonzero complex line `A ≤ W`.
With naturality of admission under the isotropy and C6 on `W`, that line is
all of `W` (`horizontal_eq_line_of_single_channel`), so `dim W = 1`, so
`dim H = 2` by the codimension-one count `jetHorizontal_finrank`. No
identification hypothesis remains.

C7 stays an input. It is not derivable from the other clauses:
`no_single_channel_of_finrank_ge_two`, instantiated on `ℂ³` in the check
file, shows the horizontal subspace there has dimension two, so every other
clause can hold while C7 fails. That is exactly why the paper needs C7 to
select `n = 2`.

## 4. `IsComplexHyperbolicPlane` enforced nothing

Mathlib has no curvature, Riemannian completeness or fundamental group for
these objects; a structure of named propositions is a wrapper. Deleted.

Correction. The curvature results are stated as what they are:
`CurvatureData.ofKernel` proves that any functional of the kernel restricted
to a complex line is equivariant under kernel-preserving equivalences, and
`kernel_line_functional_const` that it is constant on horizontal unit
directions under C6. Whether such a functional is holomorphic sectional
curvature is not addressed. No predicate in the build should be read as
"is `CH²`".

## Ledger after the correction

Proved: exact return gives the unit phase; Euler as two-step closure;
Schur's scalar return from covariance and irreducibility; the phase line
from the phase channel; proper carriage from the response requirement; the
codimension-one horizontal count; C7 with naturality and C6 gives `n = 2`;
equivariance of kernel-line functionals.

Proved on the `CH²` model (September 24): every clause, including C4, the
integral reproduction on the ball (`BallReproduction.reproduction`,
`CH2Model.c4`).

Conditional (September 25): with horizontal symmetry and the whole-space
quadratic return, tracelessness of the generator alone gives `n = 2`
(`BalancedTransport`). Tracelessness is not derived; on `CH²` the common
phase has trace `2iκ` and the traceless `diag(iκ, −iκ)` agrees with it on
the basepoint, so the choice is the residue-absorption question on `W`.
The `ℂ²` frame reconstruction (`partner_unique`) needs the same input: the
fixed determinant is what selects a vector in the horizontal line, and
under `U(2)` no equivariant partner exists (`no_invariant_partner`).

Inputs of the datum, with no theorem behind them in the abstract
development: the phase channel (C4),
C5 (`r ≠ 0`, nonzero response), C6 on the horizontal subspace, C7 as a single
horizontal line, naturality of admission. Not represented at all:
completeness, simple connectedness, curvature sign, and the identification
of the result with `CH²`.

Retained from before the review, as the review recommends:
`ReturnRealization`, `EulerAlgebra`, the conditional Schur argument, and the
computed horizontal dimension.
