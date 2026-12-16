# Concrete Gaussian rational field

`NativeGaussianRational` constructs a scalar as two normalized Lean `Rat` values. Addition, negation, multiplication and conjugation are explicit coordinate operations. Its norm is the sum of the two rational coordinate squares. The inverse is `(re / norm, -im / norm)`, with inverse zero defined as zero by that formula.

The file proves all commutative ring and involution laws, norm nonnegativity and norm zero exactly at zero, nonzero inverse cancellation, inverse uniqueness and involutivity, no zero divisors, and compact Hermitian anisotropy for two scalar coordinates. These are propositions proved for the actual operations, not fields of an assumed algebraic structure.

`NativeGaussianRationalField` assembles the proved operations and laws into Lean's `Grind.CommRing` and `Grind.Field` instances. It also proves characteristic zero, `2 ≠ 0`, `2 * inv 2 = 1`, preservation of integer and natural casts by conjugation, and compatibility of inverse, multiplication and conjugation.

The only mathematical library import is `Init.Grind.Ordered.Rat` from the pinned Lean 4.29.1 toolchain. No Mathlib, Drk, complex interpretation, point group, quarter-turn or reflection hypothesis is used. Lean's normalized rational implementation and its proved arithmetic/order laws remain imported infrastructure. This is not an axiom-free proof: the complete compiled closure retains `propext`, `Quot.sound` and `Classical.choice` as measured below.

This constructs the Gaussian rational field; it does not establish that an arbitrary encoded datum uniquely selects this carrier, and it does not construct the real or complex completion. The old finite-word quarter-turn scalar quotient remains integer-generated; adjoining fractions is a substantive extension. Connections to the original complex model are separate modules with explicitly stated Mathlib dependencies.

Validation:

- Strict pinned direct Lean `-o` builds passed for core (`builds/field-3`) and instance (`builds/instance-2`). Earlier failed local proof drafts are retained.
- `audit/summary.json` covers all 180 owned declarations, including 137 theorems, with a complete 3,741-node type/body/dependency graph and 56,193 union edges.
- Every owner's Lean builtin axiom closure agrees with both the memoized collector and independent Python union-edge reconstruction: 30 have no axioms, 127 retain all three standard axioms, 21 retain `propext` and `Quot.sound`, and 2 retain `propext`.
- The actual inspection environment, which also imports Lean for the collector, resolves 2,050 primary artifacts with 8,192 present and 8 absent optional sidecars. All were pinned before and after collection. Only this new directory and the pinned toolchain were executable import roots; neither Mathlib nor Drk appears in the import forest or graph.
- Exact source snapshots, compiler, direct strict inputs, full audit inputs, sidecar absences, compiled ownership and axiom data are retained locally. The package does not mutate the original project, main copied modules or earlier frozen packages.
