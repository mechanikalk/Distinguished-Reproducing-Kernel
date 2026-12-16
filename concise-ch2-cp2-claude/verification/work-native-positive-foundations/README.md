# Positive foundations and exact noncompact kernel

This continuation works only in the separate `concise-ch2-cp2` copy. It adds
proved positivity and inverse certificates, connects their codes to the original
execution datum, and derives positivity of the actual reciprocal-cubic kernel
on the constructed Gaussian-rational ball. It does not establish primitive
whole-datum uniqueness or axiom-free closure.

## Mathematical results

The noncompact series has explicit positive triangular coefficients. Binary-word
features give its exact finite Gram expansion; finite feature energies are
nonnegative and vanish exactly when every feature coordinate vanishes. The
features are redundant; no minimal-dimension assertion is made.

The exact inverse-cubic remainder is proved algebraically. A degree-six Pascal
bound gives a rational epsilon proof that the squared modulus of the remainder
tends to zero, with one cutoff valid for every later index. Finite-sum limit
laws then transfer nonnegative-real Gram forms to the unchanged native
hyperbolic kernel. This proves positive semidefiniteness for arbitrary finite
lists of actual ball points and Gaussian-rational coefficients. No positivity,
convergence, inner-product, or completion law is supplied as a hypothesis.

This is a rational-chart theorem. It does not construct the entire complex
carrier, an infinite completed section space, or global projective chart gluing.

## Proof data and solution membership

The new positive checker has two general syntactic rules: extract either zero
component from a checked zero sum of two squared norms, and certify a nonzero
natural numeral. Their soundness laws are proved for the constructed field.
Actual raw trees and complete numeric codecs certify anisotropy, nonzero two,
and additive halving commuting with the companion. Every old proof embeds with
its checking result preserved. This is a stronger, model-sound calculus; it is
not a claim of proof-theoretic conservativity or acceptance by the old checker.

Two-sided inverse laws and inverse uniqueness also have explicit raw trees and
numeric codes. They use only the existing guarded scalar-reflection rules:
`a != 0` remains the correct antecedent. Both the old combined checker and the
new tagged embedding accept these certificates. Exact Gaussian semantic
conclusions follow from their checked codes.

The five separate legacy membership modules prove soundness on the original
scalar sections, recover the old fixed-checker membership definitionally, and
place all five certificates at a common admitted source of the original datum.
They preserve the original packets, source sections, scalar registers,
successor and orbit. The stored proof/formula headers reproduce along that
orbit and the original four-event return remains valid. Arbitrary old members
also transfer after their complete proof tree is re-encoded. These comparisons
retain Mathlib and the existing faithful complex interpretation; they are not
primitive scalar reconstruction.

## Verification and remaining foundations

[NativePositiveFoundations.lean](NativePositiveFoundations.lean) imports the
previous scalar/compact entrypoint and the new core. Its compiled import closure
contains no Mathlib or Drk module. All new mathematical modules have strict
recorded Lean builds, complete compiled-owner axiom inventories and independent
source reviews. The inventories allow only measured subsets of `propext`,
`Quot.sound` and `Classical.choice`; no custom axiom or `sorryAx` is accepted.
They count generated helpers as well as named results, not independent claims.
There is no claim of a new whole-project build or full dependency-graph replay.

```sh
python3 verification/work-native-positive-foundations/check_entrypoint.py
```

This checks the recorded pins and compiles the entrypoint using its cached
imports. Individual strict build receipts and scope reviews are bound by
[checkpoint.json](checkpoint.json).

Remaining work includes primitive carrier/phase-family selection; recovery of
the full complex and analytic geometry; global projective structure; internal
membership of all remaining geometric propositions; and primitive whole-datum
uniqueness. The noncompact positivity theorem is currently a Lean theorem, not
an encoded native solution member. The original complex comparison still uses
Mathlib. Lean's type theory and standard arithmetic foundations remain, and the
assumptions have not been reduced to non-null existence alone.
