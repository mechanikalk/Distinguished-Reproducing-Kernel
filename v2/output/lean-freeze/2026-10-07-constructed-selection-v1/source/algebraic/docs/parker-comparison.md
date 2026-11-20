# Parker Comparison

Reference point:

```text
John R. Parker, Notes on Complex Hyperbolic Geometry.
https://maths.dur.ac.uk/users/j.r.parker/img/NCHG.pdf
```

Parker's notes give the standard complex-hyperbolic background that this
project should not pretend to rediscover:

- Hermitian forms of signature `(2,1)` on `C^3`;
- the projective negative-line model of `CH^2`;
- ball and Siegel models, with Cayley transforms between them;
- `PU(2,1)` and the isometry classification;
- the boundary as the one-point compactification of the Heisenberg group;
- horospherical coordinates, the Cygan metric, and CR boundary geometry;
- complex geodesics, totally real planes, and distance/cross-ratio formulae.

Those pieces are background infrastructure for this project.  The paper's
contribution should therefore be stated differently: it is not "CH2 has a
Hermitian projective/null model."  That is standard.  The contribution is to
organize a Wildberger-inspired algebraic calculus around the standard model.
One particularly useful boundary marker is Parker's cross-ratio section:
Parker records the Koranyi--Reimann complex cross-ratio, but then uses its
absolute value for the distance formulae.  Our cross-ratio layer keeps the
complex projective expression itself and proves quotient/descent and symmetry
laws for it.

## What This Project Adds

The manuscript and Lean path develop the following material as intrinsic CH2
geometry:

- a projective pair calculus with `eta_H`, `q_H`, and Gram-determinant
  degeneracy stated as algebraic invariants rather than metric-distance
  formulae only;
- a null-join witness for zero quadrance, including quotient-level
  distinctness conditions;
- a polar-spread language for positive poles and boundary chains;
- a triple-product phase-class calculus and finite set of quotient laws;
- a cross-ratio algebra with projective descent and swap/conjugation laws;
- a compactified Heisenberg contact calculus including pair kernels, triple
  products, cross-ratio readouts, contact density, similarities, and inversion;
- a normalized-ball kernel calculus with left-normalized phase/contrast
  factorization;
- an integrated CH2 readout package that keeps application labels downstream;
- a finite Hermitian/involution incidence program over fields with involution,
  including the checked order-two model, aggregate representative-count and
  equivalence-based source constructors for the standard Fin3 route, direct
  component-cardinality-to-source constructors, finite norm-fiber slice counts
  for normalized support charts, the `ofNormStar`/`cardDataOfNormStar` bridge
  from the norm-star identity to component-cardinality data, the concrete
  Frobenius-star instantiation of that bridge, explicit coordinate-axis row
  normal-form packets, two-coordinate positive-pole representative
  normal-form packets, nonzero-pivot full-support representative normal-form
  packets, a mixed full-support trace/frame diagonal-algebra layer with
  unit-norm, nonzero-row, projective-injectivity, denominator-nonvanishing, and
  fixed-parameter normal-form bridges, the scalar Frobenius trace-pairing
  source for the mixed branch, a global support-chart dispatcher, and the
  checked general rank-two scalar-plane source route.

## Parker Boundary Table

| Parker gives as standard background | This project derives or packages |
| --- | --- |
| Hermitian `(2,1)` projective model and null boundary. | `eta_H`, `q_H`, Gram-determinant quadrance, and quotient-safe null-join witnesses. |
| Positive polar vectors, complex geodesics, and boundary chains. | Polar spread as the same pair calculus applied to dual positive-pole data. |
| Koranyi-Reimann cross-ratio and metric-distance formulae, with Parker focusing on the absolute value. | Projective descent plus swap, inverse, double-swap, and conjugation laws for the complex cross-ratio itself. |
| Heisenberg compactification, Cygan metric, CR boundary geometry, and standard boundary transformations. | Boundary pair kernels, triple/cross-ratio readout covariance, compactified chart-transition interfaces, and Lean-facing contact/readout laws. |
| Ball and Siegel coordinate models over `C`. | Normalized ball-kernel ratios and phase/contrast factorization. |
| Classical complex-hyperbolic geometry over `C`. | Finite Hermitian/involution incidence targets, the checked `F_4/F_2` prototype, aggregate representative-count constructors, and the rank-two finite-field source route. |

This table is intentionally not a global priority claim about the whole
complex-hyperbolic literature.  Some entries, especially Cartan-type phases,
cross-ratio identities, and finite unitals, have classical relatives elsewhere.
The point is narrower: Parker's notes do not present these ingredients as a
single Wildberger-inspired algebraic calculus with projective quotient laws,
finite-field theorem targets, and Lean-facing interfaces.

## Discipline

When Parker already provides a construction, this project should cite it as
background and then state precisely what algebraic packaging or finite-field
generalization is being added here.  DRK/FPL cues follow the same rule:

```text
external cue -> CH2-native definition/proposition -> optional application
```

This keeps the paper from importing application concepts into the core while
also avoiding a false novelty claim for standard complex-hyperbolic geometry.
