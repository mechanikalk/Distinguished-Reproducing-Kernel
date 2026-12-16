# A source exists once a field does

Every recovery theorem in the [intrinsic bits](../work-native-intrinsic-bits/README.md) and [orbit return](../work-native-orbit-return/README.md) packages takes a source as a premise. None constructs one. This package constructs one. [model_start](ClaudeStart.lean) proves the primitive start conditions for the Hermitian plane over a field, and [model_source](ClaudeSource.lean) feeds that into the existing equivalences. The proofs use no axioms. The premise that remains is the field.

This is an independent copy of `concise-ch2-cp2`, cloned from the working tree shortly after commit `e4cbda77`. The original tree and its predecessor snapshots are unchanged.

## What is proved

Let F be a type with the operations and laws of [Fld](ClaudeField.lean). Put X = F × F, e = (1, 0), f = (0, 1), o = (0, 0), and let Q x y hold when 1 + x₁ȳ₁ + x₂ȳ₂ = 0. This is orthogonality of the homogeneous points (1, x) and (1, y) for the compact form.

| Theorem | Statement |
| --- | --- |
| `model_start` | `Start Q e f o` |
| `model_tests` | `DualTests Q e f o` |
| `model_source` | Some table K has `OrbitSource K e f o`, and `Links K` agrees with Q on every pair. |
| `model_chart` | That K has `IntrinsicChart K e f o` and `PointLogic K`. |
| `model_return` | The compact cubic `Dual Q e true` returns exactly at e, f, o and its links agree with Q. |
| `model_whole` | `WholeComparison (Dual Q e true)` |
| `model_pair` | The compact and noncompact tables are partners on the same marks. |
| `source_exists` | Some type, table and marks form a source. |

`Start` unfolds to 19 definitions on a binary relation. The existing theorem `dual_tests_start` identifies it with `DualTests`, and `orbit_sources` turns that into a source. So the whole package of `ProbeFrame`, `OrbitSeparated`, `Thin` and the path equation holds for this K.

## The premise

`Fld F` asks for a commutative field with an involutive automorphism `conj`, and four further properties. Write N(a) for a · conj a.

* Equality is decidable: for all a and b, a = b or a ≠ b.
* One is not zero.
* The norm is anisotropic on pairs: N(a) + N(b) = 0 forces a = 0 and b = 0.
* Sums of two norms are norms: for all a and b, some t has N(t) = N(a) + N(b).

`conj` may be the identity. In that case the last two say that F is formally real and Pythagorean.

The [comparison](mathlib-comparison/ClaudeComplex.lean) checks with Mathlib that ℂ with complex conjugation and ℝ with the identity are instances. It therefore proves `complex_source`: a source exists on ℂ × ℂ with incidence 1 + x₁ȳ₁ + x₂ȳ₂ = 0. That proof uses `propext`, `Classical.choice` and `Quot.sound` through Mathlib's real numbers. It is outside the axiom-free entry point.

## How each clause is met

| Clause of `Start` | Witness |
| --- | --- |
| origin, unit, reverse | (0, 0) has no partner, (1, 0) has the partner (−1, 0), and the form is Hermitian. |
| axis | [row_inj](ClaudeStart.lean): any point is determined by its partners. |
| detect | A point with a nonzero coordinate has a partner on that axis. |
| exchange | The coordinate swap. It fixes the multiples of (1, 1). |
| orbits | For x ≠ 0 take t with N(t) = N(x₁) + N(x₂). The map [rot](ClaudeStart.lean) is unitary and sends x to (t, 0). |
| slide | Translation by (1, 0). |
| read | (x₁, 0) has the same first coordinate as x. |
| move | Multiplication by the nonzero scalar. |
| Commute | [par_scal](ClaudeStart.lean): a parallel relation fixing the origin is multiplication by one scalar. Scalars commute. |
| ContactUnit | The point reflection x ↦ −x. It moves (1, 0) to its partner. |

Norm closure is used once, for `orbits`. Anisotropy gives every nonzero point a partner and makes 1 ≠ −1.

## What this shows and what it does not

A source exists on the complex plane, so the recovery theorems are not vacuous. Before this package no proof in the tree established that.

The same proof gives `real_source` on ℝ × ℝ. The start conditions therefore do not select the complex numbers, and they do not select a complete field. Selection of the full complex compact dual stays open.

The following remarks are arguments on paper, not Lean theorems. Anisotropy and norm closure together force characteristic zero, so no plane over a finite field is an instance. A number field is not an instance either. With `conj` the identity the smallest instance is the Pythagorean closure of ℚ.

## What remains

The remaining premise is an instance of `Fld` built without axioms. ℝ and ℂ from Mathlib use all three. The natural candidate is the Pythagorean closure of ℚ: adjoin √(1 + x²) repeatedly. Formal reality passes up each step without an ordering, since the radicand is a sum of squares. The work is in three places.

1. ℚ with honest equality, decidable equality and a decision for squares, from core `Nat` alone. Core `Int.mul_comm` already uses `propext`, so the integers need rebuilding.
2. The quadratic step: a decision for squares in K(√c) from one in K, and the field laws on pairs.
3. The union of the tower as one type with honest equality, with a schedule that reaches every element.

Until that exists the statement is: axiom-free given a field, or premise-free given the three standard axioms. It is not yet both.

## The normaliser

Core automation is unusable here. `simp`, `omega` and `ac_rfl` each introduce `propext`. [fring](ClaudeField.lean) is a tactic that proves ring identities by emitting applications of about twenty lemmas derived from the field laws. It handles `conj` and projections of explicit pairs. Its output is an ordinary proof term, checked by the kernel like any other. The tactic's own code is a program and is excluded from the declaration audit below.

## Verification

[The audit](audit.json) covers all 165 mathematical declarations owned by the four modules, including 126 theorems. Every one has an empty axiom list. 119 theorems reach no `Nat`, `Int`, `Bool` or `List`. The other seven are the entry theorems that pass through the existing `Dual Q e true`, whose sign argument is a `Bool`. `model_start` reaches none of them.

The modules import the predecessor snapshots in this copy and no Mathlib or Drk. From this directory:

~~~sh
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --mathlib
~~~

The first command recompiles the four modules with warnings as errors and regenerates [audit.json](audit.json) and [core-owners.json](core-owners.json). The second also compiles the comparison and requires its axioms to lie within the standard three. No kernel replay from an empty environment has been run for this package.
