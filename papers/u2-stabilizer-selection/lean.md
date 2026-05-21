# Lean Map: U2 Stabilizer Selection From CH^2

Planned canonical Lean module:

- `Drk.Papers.U2StabilizerSelection`

Possible later support modules:

- `Drk.Upstream.Geometry.ComplexHyperbolic`
- `Drk.Upstream.Geometry.ProjectiveStabilizer`
- `Drk.Papers.Common.HermitianFrame`

## First Formal Layer

The first Lean pass should avoid depending on a full `PU(2,1)` formalization. Model the core result abstractly:

- a complex two-dimensional Hermitian frame `E`;
- a unit shell and complex-line projection as fields or interfaces;
- a centered local reproduction datum containing `E`, its Hermitian form, shell, and line projection;
- a compact automorphism predicate preserving the datum;
- the theorem that the full preserving group is the unitary group of `E`;
- the dimension-two identification with `U(2)`;
- the group quotient statement `U(2) ~= (SU(2) x U(1))/Z2` if the existing group API makes this low-friction.

## Geometry Layer To Add Later

After the upstream geometry interface exists, connect the abstract theorem to:

- negative lines in a signature `(2,1)` Hermitian vector space;
- the `CH^2` ball/projective models;
- interior point stabilizers in `PU(2,1)`;
- boundary null-line stabilizers and the residual `U(1)` quotient frame;
- sectoral partial reproductions such as complex geodesics, real slices, boundary circles, and Hopf fibers.

## Deferred

- electroweak or Standard Model interpretation;
- coupling constants, charges, symmetry breaking, mass spectra, generations, and `SU(3)`;
- any claim that proper compact subgroups are impossible. The paper only claims that `U(2)` is the full compact automorphism group before extra choices or degenerations are imposed.
