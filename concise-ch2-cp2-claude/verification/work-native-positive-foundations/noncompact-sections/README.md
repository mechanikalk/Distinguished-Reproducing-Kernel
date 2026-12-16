# Positive finite hyperbolic features

`NativeHyperbolicFiniteGram` is the three-module mathematical entrypoint. For
every natural cutoff `N`, it constructs positive finite features for
`sum (n < N), ((n+1)(n+2)/2) * overlap(z,w)^n` over the constructed
Gaussian-rational field. `overlap` is exactly `NativeDatumKernelDomain.overlap`.

`NativeHyperbolicWordFeatures` constructs tensor monomials indexed by binary
words of length `n`, and proves that their Gram sum is `overlap(z,w)^n`.
Summation is finite recursion. The dot-pairing diagonal is explicitly the sum of
Gaussian-rational norms, with nonnegativity and the zero case proved.

`NativeHyperbolicFiniteFeatures` combines degrees below `N` using the actual
positive rational coefficients from `NativeHyperbolicSeries`. Its pairing is a
weighted sum of the tensor dot pairings, and its energy is the corresponding
rational weighted norm sum. Reproduction, Hermitian symmetry, linearity and
positive definiteness on the explicit coefficient carrier are proved. The
coherent-vector Gram is exactly the inverse-cubic partial sum.

`NativeHyperbolicFiniteGram` takes arbitrary finite lists of points and scalar
coefficients. Their Gram form equals the pairing of their summed coherent
vectors, and equals an explicitly nonnegative rational energy embedded in the
field. This establishes finite positive semidefiniteness without a PSD premise.
It is valid for arbitrary points; the ball restriction is needed only for the
final connection to the original reciprocal kernel.

`native_kernel_feature_remainder` proves that, on the actual rational open ball,
the unchanged `NativeJointGenericSentence.kernel ... false` minus this finite
positive kernel is precisely `NativeHyperbolicSeries.remainder`. Thus these
features are linked to the exact target kernel, with a calculated error, rather
than being an unrelated positive example.

Binary words retain repeated commuting monomials. The feature coordinates are
deliberately redundant. Positive definiteness is on that explicit coordinate
carrier; no minimal rank, coordinate uniqueness for all represented functions,
or arbitrary-function membership algorithm is claimed. No analytic convergence,
infinite Hilbert completion, full complex scalar-carrier recovery, or primitive
whole-datum uniqueness is proved by these modules. The Gaussian field and Lean
foundational dependencies remain; Mathlib, Drk, `ComplexInterpretation`, an
inner-product structure, and a PSD assumption are not imported.

The separate `hyperbolic-series` package supplies the exact coefficient formula,
native Pascal-binomial identification and inverse-cubic remainder. Its source is
kept independently stable. All proof sources here have recorded strict builds.
`owned-axioms.json` is a complete owned declaration inventory using built-in
`collectAxioms`; `summary.json` binds its source/build/artifact/import evidence.
This bounded check does not claim a fresh full external artifact-forest audit.
