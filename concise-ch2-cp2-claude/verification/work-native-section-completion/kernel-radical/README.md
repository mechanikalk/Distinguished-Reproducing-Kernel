# Exact native hyperbolic Gram algebra and radical

`NativeHyperbolicGramRadical` is the two-module entrypoint. It imports the frozen
Mathlib-free exact native kernel positivity construction from the preceding
checkpoint and works with its original finite row lists and response function.

`NativeHyperbolicGramAlgebra` proves exact kernel Hermitian symmetry and the
finite Gram form's additivity, conjugate linearity in its first list, and
linearity in its second list. List concatenation adds rows, and `scaleRows`
multiplies each row coefficient. `BallRows` requires the row centres to belong
to the actual constructed Gaussian-rational ball.

`NativeHyperbolicGramRadical.null_orthogonal` proves that a list with zero
self-Gram is orthogonal to every other ball-supported list. The proof uses the
already established PSD theorem on an explicit finite perturbation; a nonzero
cross-Gram would give a negative rational self-Gram. No new positivity or
inner-product hypothesis is supplied.

`self_zero_iff_response_zero` identifies the null radical exactly with zero
kernel response at every ball point. Singleton kernel rows supply the forward
direction; finite summation supplies the reverse. This is the equality needed
to put a positive pairing on native finite rows modulo equality of responses.

`cauchy_schwarz` proves

`norm (gram a b) ≤ (gram a a).re * (gram b b).re`.

Here `norm` is the existing squared complex modulus, not its square root. The
zero-diagonal case uses null orthogonality; the positive-diagonal case uses
another explicit finite PSD perturbation.

All statements concern the exact native reciprocal-cubic kernel over the
constructed Gaussian-rational ball. The Gaussian field, the ball domain and the
measured Lean foundations remain. No completion, full complex carrier selection,
or primitive whole-datum uniqueness is claimed. Mathlib and Drk are not imported.
The two strict proof builds and complete owned builtin-axiom inventory are bound
in `summary.json`; this is not a new complete external artifact-forest audit.
