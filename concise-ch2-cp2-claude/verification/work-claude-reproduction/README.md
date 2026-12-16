# Positive reproduction on the model plane

The [model package](../work-claude-model/README.md) showed that the start conditions hold on the plane over the real numbers as well as the complex numbers. The October selection argument in `Concise/FourFamilySelection.lean` excludes the real family by a different condition: reproduction of the kernel under a positive measure. This package connects the two on the model plane. It adds new modules only. No earlier Lean file is changed.

## What is proved

F is a field as in [Fld](../work-claude-model/ClaudeField.lean), the plane is F × F, and Q x y means 1 + x₁ȳ₁ + x₂ȳ₂ = 0. A projective point is a triple, and `up x = (1, x₁, x₂)` places the plane inside. The kernel is `kk x y = (x₀ȳ₀ + x₁ȳ₁ + x₂ȳ₂)³`.

| Theorem | Statement |
| --- | --- |
| [dual_iff](ClaudeTable.lean) | The relational table `Dual Q e true` has `z` at the cell `(x, y)` exactly when `z` is the unit-axis point with coordinate `kk (up x) (up y)`. |
| [table_zero](ClaudeBridge.lean) | `Q x y` holds exactly when the cell `(x, y)` is labelled by the origin. |
| [positive_reproduction](ClaudeDesign.lean) | If some `j` has `j² = -1` and `conj j = -j`, a finite positive functional `L` has `L (z ↦ kk x z · kk z y) = kk x y` for all projective `x` and `y`. |
| [real_no_reproduction](ClaudeReproduce.lean) | If `conj` is the identity, no linear functional reproduces the kernel, even for `x` and `y` in the plane only. |
| [reproduction_selects](ClaudeBridge.lean) | A finite positive reproducing functional forces `conj` to differ from the identity. |
| [table_average](ClaudeBridge.lean) | Under a reproducing functional, the label at `(x, y)` is the functional applied to the product of labels `z ↦ K(x, z) K(z, y)`. |

All of these have empty axiom lists.

A finite positive functional is built from point evaluations by addition and by multiplication with a norm `c · conj c`. That is a finitely supported positive measure. A linear functional is additive, homogeneous and respects pointwise equality. Every finite positive functional is linear, so the real exclusion covers them.

## The table is the kernel

`Dual` is defined through dilations, probe sums and a pairing, each quantified over relations. On the model each is computed.

* [dil_scal](ClaudeTable.lean): every dilation is multiplication by one scalar. So the relational product of axis points is the field product.
* [probe_add](ClaudeTable.lean): every probe sum agrees with vector addition on the axis. The proof passes through a pair of independent points, where two coordinates pin the sum.
* [pairing_iff](ClaudeTable.lean): the relational pairing of `x` and `y` is the axis point with coordinate `x₁ȳ₁ + x₂ȳ₂`.

Hence the label is `(1 + h x y)³` on the axis, and each cell has exactly one label.

## The reproducing measure

The functional has 31 nodes with entries in 0, ±1, ±j.

| Nodes | Count | Weight |
| --- | ---: | ---: |
| one nonzero entry | 3 | 1/2 |
| two nonzero entries, relative phase in 1, −1, j, −j | 12 | 1/24 |
| three nonzero entries, two relative phases | 16 | 1/96 |

Averaging over the four phases of an entry removes every monomial in which that entry and its conjugate occur to different degrees. The remaining condition is a positive cubature for the cubic moments of the triangle, which the weights 1/2, 1/6, 1/6 on the vertices, edge midpoints and centre satisfy. The proof is by three phase-sum lemmas and one polynomial identity.

Six of the nodes have first entry zero. They lie on the line at infinity of the chart. An affine design also exists, but the smallest one found has denominators near 13,680 and is not formalised.

## Why the real case fails

With `conj` the identity the integrand is a polynomial in z alone. Reading the moment of z₀²z₁²z₂² through the mixed difference of the cube gives 96. Reading 16 times the same moment through two second differences gives 0. Both readings are forced by reproduction at chart points. Over a field with a nontrivial involution the two readings are moments of different monomials, z₀z₁z₂ times its conjugate against z₀z₁² times the conjugate of z₀z₂², and no conflict arises. The argument follows `RealHomogeneousPowerObstruction`, which also works with a linear functional.

## Comparison with Mathlib

[ClaudeComplexBridge](mathlib-comparison/ClaudeComplexBridge.lean) instantiates the two sides and uses Lean's three standard axioms.

* `complex_positive_reproduction`: ℂ has the functional, with `j = Complex.I`.
* `real_no_linear_reproduction`: ℝ has none.
* `complex_measure_reproduction`: a finite measure μ on a finite index set, with labels in ℂ³, satisfies `Concise.FourFamilySelection.Reproduces kk (· * ·) μ lab`. This is positive-measure reproduction in the literal form used by the selection argument.

## Scope

These results concern the model plane. They do not yet apply to an arbitrary source.

* **Bridge.** On the model the relational table and the reproduced kernel are the same object, and positive reproduction separates ℂ from ℝ. Transferring this to every source needs a representation theorem: each relation satisfying the start conditions is the plane over its recovered scalars. That is not proved here.
* **Involution without j.** Existence is proved when the field contains `j`. A field with a nontrivial involution and no such `j` is not covered.
* **Family coverage.** Not closed. Within planes over fields as in `Fld`, the choice left is the involution, and positive reproduction rules out the identity. The quaternionic and octonionic families are outside `Fld`, whose multiplication is commutative. On the model, commutativity is what the `Commute` clause of the start conditions uses, but no theorem here shows that `Commute` fails over a noncommutative scalar ring. The same representation theorem would settle coverage.
* **Dimension.** The plane has two coordinates by construction. This package says nothing about other dimensions.

## Verification

[The audit](audit.json) covers 141 mathematical declarations in five modules, including 90 theorems. Every one has an empty axiom list. 85 theorems reach no `Nat`, `Int`, `Bool` or `List`; the other five mention `Dual Q e true`, whose sign argument is a `Bool`. [ClaudeRing](ClaudeRing.lean) is a faster form of the `fring` normaliser; its program code is excluded from the audit and its output is checked by the kernel. No kernel replay from an empty environment has been run.

~~~sh
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --mathlib
~~~
