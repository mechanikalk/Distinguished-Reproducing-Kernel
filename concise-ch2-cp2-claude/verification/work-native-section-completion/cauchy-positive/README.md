# Derived anisotropy on Cauchy scalar classes

`NativeCauchyScalarPositive.anisotropy` proves, for the actual concrete quotient
`NativeCauchyScalars.CompletedScalar`, that

`star(a)*a + star(b)*b = 0` implies `a = 0` and `b = 0`.

The proof starts with rational nonnegativity of the two pointwise Gaussian
norms. If the squared modulus of their sum is below `epsilon²`, each component
norm is below `epsilon`. Therefore a sequence of norm sums equivalent to zero
has both original sequences equivalent to zero. Exact quotient equality then
gives the stated anisotropy theorem. The representative-level lemma works for
arbitrary sequences; no boundedness, inverse or completeness premise is needed.

`star_mul_self_zero` is the one-component consequence. No positive-field law,
anisotropy interface, inner product or Mathlib/Drk import is supplied. The
concrete Gaussian starting field, Cauchy quotient construction and measured Lean
foundations remain. This module does not by itself prove metric completeness,
identify the quotient with the original full complex carrier, complete a
section space, or prove primitive datum uniqueness.

The strict mathematical build is `0002`; `0001` is preserved and failed only on
inference of an implicit quotient representative. `owned-axioms.json` includes
every owned declaration via Lean's builtin axiom collector. `summary.json`
binds current source, snapshots, artifacts and direct import/compiler evidence;
it does not claim a fresh full external artifact-forest audit.
