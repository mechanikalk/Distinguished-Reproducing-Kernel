# Lean Map: Finite Closure Symmetry On CH^2

Planned canonical Lean module:

- `Drk.Papers.FiniteClosureSymmetryCH2`

Current status: the module exists and contains the compact finite-symmetry
source handle, quotient residual scalar source handle, and the proved rational
identity `quotientResidualScalar_eq_commonDenominator`.  It also proves the
first four quotient residual-weight identities for the neutral, charged-lepton,
up-type, and down-type base classes, and exposes these through
`FirstMatterQuotientWeightTarget` for downstream particle/excitation intake.

Likely support modules:

- `Drk.Papers.Common.HermitianFrame`
- `Drk.Upstream.Geometry.ComplexHyperbolic`
- `Drk.Upstream.Geometry.ProjectiveStabilizer`
- `Drk.Papers.NoFreeParameters`

## First Formal Layer

Avoid a full `PU(2,1)` formalization at first.  Start with abstract structures:

- a rank-three complex carrier `V`;
- a one-dimensional evaluation line `L`;
- a rank-two Hermitian frame `E`;
- a decomposition interface `V = L ⊕ E`;
- a finite local datum containing `E`, its Hermitian form, unit shell, and line
  projection;
- a theorem that preserving the finite local datum gives the unitary group of
  `E`;
- an abstract shared-determinant compact group
  `S (U 3 x U 2)`;
- the quotient presentation
  `S(U(3) x U(2)) ~= (SU(3) x SU(2) x U(1))/Z_6`.
- quotient scalar coordinates `A1` and `Y2` on the shared `Z_6` lattice and
  selected local-frame `Z_2` lattice;
- the residual scalar normalization theorem
  `Q = A1/6 + Y2/2 = (A1 + 3Y2)/6`.
- the first residual-weight identities
  `Q_DRK = 0, -1, 2/3, -1/3` for the carrier-singlet and fundamental
  carrier-textured base orientations.

## Geometry Bridge

After the complex-hyperbolic model exists, connect the abstract structures to:

- a Hermitian vector space of signature `(2,1)`;
- negative complex lines in `P(V)`;
- the affine ball chart for `CH^2`;
- finite evaluation lines `L_x`;
- positive complements `E_x = L_x^perp`;
- the interior stabilizer calculation in `PU(2,1)`.

## Closure Bridge

The key FPL-facing theorem target is the shared scalar normalization principle:
the rank-three carrier phase and rank-two local-frame phase are not independent
under exact representative-level closure.  Initially this can be an interface:

```text
SharedScalarNormalization V E :=
  preserving finite closure datum implies det_A * det_B = 1
```

Later this should be tied back to the no-residual-scalar and exact
closed-state normalization results in `Drk.Papers.NoFreeParameters`.

## Quotient Residual Scalar Bridge

The particle/excitation program consumes the quotient residual scalar as an
upstream theorem handle, so this paper should expose it before any response-row
interpretation:

```text
QuotientResidualScalar A1 Y2 :=
  Q = A1/6 + Y2/2 = (A1 + 3Y2)/6
```

Here `A1` is the shared determinant coordinate on the `Z_6` quotient lattice
and `Y2` is the selected local-frame Cartan parity coordinate embedded into
the same lattice by the factor `3 : Z_2 -> Z_6`.  The theorem states only the
quotient normalization.  It does not import electromagnetism, a gauge field, or
a photon-like source equation.

The first matter-weight arithmetic is intentionally kept here rather than in
the particle module:

```text
carrier singlet, balanced Y6=-3:
  k=+1 -> Q_DRK=0
  k=-1 -> Q_DRK=-1

fundamental carrier texture, Y6=1:
  k=+1 -> Q_DRK=2/3
  k=-1 -> Q_DRK=-1/3
```

These identities are admissible quotient labels only; stability, spin,
mass/inertia, and particle-row promotion are downstream particle-excitation
obligations.

## Deferred

- representation assignments and physical-sector naming;
- Standard Model dynamics;
- observed charges, couplings, Higgs breaking, generations, mass spectra,
  confinement;
- any claim that `SU(3)` is the holomorphic isometry group of `CH^2`.

The manuscript's formal target is intrinsic finite closure symmetry and its
natural projection quotients.
