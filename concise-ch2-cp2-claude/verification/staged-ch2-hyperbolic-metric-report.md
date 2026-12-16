# Scratch hyperbolic triangle proof on the actual positive cone

The domain is `Positive x`, defined by strict positivity of the actual Hermitian form `diag(1,-1,-1)` on homogeneous vectors. Every positivity hypothesis is explicit. The affine lift is positive exactly on the source's complex two-ball, as proved in the separately checked PositiveCone draft. No metric on the full projectivization is asserted here.

`orthogonal_cauchy` derives Cauchy–Schwarz on the negative orthogonal complement of a positive vector. For a nonzero residual v its signed norm is strictly negative. Projecting u away from v leaves another vector in the same orthogonal complement, whose energy is nonpositive. The literal signed projection norm identity and multiplication by the negative energy give the inequality. The v=0 case is included explicitly. No negative-complement inner product or Cauchy inequality is assumed.

`unit_overlap_bound` expands the actual mixed projected pairing for three unit-energy positive vectors. The complex norm triangle inequality and the derived complement Cauchy inequality give
`|h(x,z)| ≤ |h(x,y)||h(y,z)| + sqrt(|h(x,y)|²−1)sqrt(|h(y,z)|²−1)`.
This proof does not need an additional phase-alignment premise. Zero projection/residual cases remain covered.

`normalize` uses the inverse positive square root of the actual energy. Its scale is proved nonzero, its energy is proved one, and normalized pair modulus is proved invariant under arbitrary nonzero complex representative scales. `vectorDistance_triangle` applies the independently checked scalar arcosh addition helper to the proved geometric bound. It concludes the triangle law for `2 arcosh sqrt η` on positive homogeneous representatives.

The analytic helper's bound premise is discharged by `unit_overlap_bound`; it is not an assumed geometric distance inequality. The complete compiled route is checked down to the actual signed projection, negative-definiteness, reverse Cauchy, ordinary complex norm triangle, and pinned hyperbolic-function identities. `CH2Distance` and `MetricFromKernel` are excluded from the route.

This file supplies the scale-invariant triangle ingredient for a separate actual-positive-projective-ray MetricSpace packaging. The complex field, Hermitian/module laws, square-root/arcosh analysis and ordinary Lean foundations remain explicit substrate. No internal ProofMember certification, independent Riemannian path-length identification, or metric on null/negative projective rays is claimed.

Independent read-only review by audit_runner found the normalized bound and triangle proof sound, with all positivity guards and zero residual branches retained. Exact compilation, axiom and route audit results are in the companion manifest.
