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

## Local verification

The nine files have 65 theorems and 14 definitions. All declarations carry `#print axioms` checks. To rebuild against the existing induced package, run in this directory

```sh
set -e
ulimit -s 65520
for suffix in Minor Blocks Pole Lagrange Read Basis Volume Riesz Recovery
do
  module="ReturnExterior$suffix"
  sh lean.sh -s 131072 -o "$module.olean" "$module.lean" > "$module.log"
  test "$(grep -c 'does not depend on any axioms' "$module.log")" \
    = "$(grep -c '^#print axioms ' "$module.lean")"
done
```

This checks Lean elaboration and declaration dependencies against the predecessor artifacts. No independent kernel replay is included in this lab.
