# Polar-line spread from the return datum

[The endpoint](ReturnExteriorRecovery.lean#L50) has one premise, `Concise.ContactInput.datum Q`. It uses the chart recovered by `hg_from_return` in the induced package. The chart has a radial axis with relational addition, multiplication and adjoint. The argument works with either sign on that same chart.

For homogeneous triples let \(H_s(A,B)=a_0b_0^*+s(a_1b_1^*+a_2b_2^*)\) with \(s=\pm1\). The [exterior pairing](ReturnExteriorPole.lean#L55) is

\[
 E(A,B;C,D)=H_s(A,C)H_s(B,D)-H_s(A,D)H_s(B,C).
\]

The [pole](ReturnExteriorPole.lean#L50) is built separately from the three alternating minors of \((A,B)\), applying the signs \((1,s,s)\) and the adjoint. [The volume equation](ReturnExteriorVolume.lean#L76) and [its converse](ReturnExteriorRiesz.lean#L87) characterize that pole uniquely by

\[
 H_s(X,P_{AB})=\det[A;B;X].
\]

[Both inputs are incident with their pole](ReturnExteriorVolume.lean#L111). These results include singular input pairs.

[Signed Cauchy–Binet](ReturnExteriorLagrange.lean#L82) gives the [mixed formula](ReturnExteriorLagrange.lean#L109)
\(H_s(P_{AB},P_{CD})=E(C,D;A,B)=E(A,B;C,D)^*\).
In particular the norm of a pole is the Gram determinant of its spanning pair.

The [polar-line reading](ReturnExteriorRead.lean#L40) is the previously recovered projection reading on the poles. [Its formula](ReturnExteriorRead.lean#L79) is

\[
 q=1-t,\qquad t=\frac{E(A,B;C,D)E(A,B;C,D)^*}{E(A,B;A,B)E(C,D;C,D)}.
\]

[Existence and uniqueness](ReturnExteriorRead.lean#L97) hold exactly when both Gram determinants are nonzero. [A change of spanning pair](ReturnExteriorBasis.lean#L95) scales the pole by the adjoint of the determinant, including for singular changes. [Independent invertible changes](ReturnExteriorBasis.lean#L115) preserve the two readings and their domain.

This recovers relational versions of the exterior results in the historical QuadranceSpread development. It does not identify the scalar axis with the analytic complex numbers, discharge the return datum itself or close the historical Mathlib signatures.

## Verification

All nine exterior modules are included in the combined kernel replay. Together they contribute 65 theorems and 14 definitions. The [scope report](scopes.md) gives the dependency closure of the result from the literal datum.

## Earlier statements

These are mathematical correspondences to entries in the historical `Concise.QuadranceSpread` namespace. The original statements quantify over specific homogeneous triples and matrices over the complex numbers. The current statements express operations and measurements by their graphs in the recovered chart. Domain conditions matter when a polar vector has zero norm.

| Earlier name | Current proof and scope |
|---|---|
| `pole_norm` | [The self-pairing of the pole](ReturnExteriorLagrange.lean#L122) equals the exterior self-pairing of the two spanning vectors. |
| `pole_pair_domain` | [The domain equivalence](ReturnExteriorRead.lean#L97) derives existence and uniqueness from the two nonzero self-pairings and conversely. |
| `exterior_modulus_eq_pole_modulus` | [The paired calculations](ReturnExteriorRead.lean#L58) agree on the stated domain. |
| `polarLineSpread_formula` | [The sum with the normalized exterior value](ReturnExteriorRead.lean#L79) is the recovered unit. |
| `polarLineSpread_basis_change` | [Independent changes](ReturnExteriorBasis.lean#L115) preserve the reading for both nonzero determinants. |
| `polarLineSpread_volume_independent` | [Common rescaling](ReturnExteriorRecovery.lean#L40) of the two poles by the adjoint of a nonzero factor preserves the reading. |
| `gramDet2_eq_det` | The [two-by-two formula](ReturnExteriorPole.lean#L55) is expanded directly. Identification with the older matrix determinant operator remains outside this proof. |
