# Ordered rational field and historical recovery

The fresh replay checks **63 original historical propositions**. They include `Concise.CubicBridge.model_weights` and `Concise.CubicBridge.coefficient_source`. The first identifies the ten complex weights with the natural multiplicities in the checked cubic expansion. The second matches the actual ordered exponent pairs. These identities verify the implemented cubic. Selection of degree three from simultaneous constraints remains separate.

All 113 support statements shared by the 370 Cauchy cases now check, including all 33 previously open rational obligations. Altogether 146 of 470 supporting proof obligations check, up from 106. The count of 63 excludes every supporting declaration, every helper and all newly generated membership proofs.

## Proofs

The seven earlier fragments from the pinned ObservedReturn archive run before the following additions. Each fragment uses the preceding environment. The exact combined input appears in [arith-input.txt](arith-input.txt).

* [Signed.lean](Signed.lean) derives integer addition, multiplication, cancellation and exact division by the relevant gcd.
* [Fraction.lean](Fraction.lean) represents a rational `x` at scale `d` by the integer equality `x.num*d = n*x.den`. Coprimality of the reduced numerator and denominator yields uniqueness when `d` is positive. The proof handles the actual gcd reductions in Lean's addition and multiplication operations.
* [Rules.lean](Rules.lean) uses these representations to prove associativity, distributivity, cancellation by the inverse and power recursion. [Compare.lean](Compare.lean) proves that Lean's comparison test agrees with integer cross multiplication, giving transitivity and antisymmetry.
* [OrderRules.lean](OrderRules.lean) and [Instances.lean](Instances.lean) establish compatibility with translation and positive multiplication, rational representation by the numerator and denominator, and the remaining proof fields of the original rational instances.
* [Constants.lean](Constants.lean) and [Continuity.lean](Continuity.lean) handle Cauchy constants and compatibility of addition, negation and multiplication with Cauchy equivalence. For products the estimates require only a tail bound on each sequence.
* [Historical.lean](Historical.lean) and [Cubic.lean](Cubic.lean) prove 63 original statements. The [inventory](arith-index.md) gives the complete names and proof map.

## What is still open

The original dependency graph has 386 candidate statements in this part of the audit. The following disjoint groups account for the 323 still outstanding.

| Open statements | Remaining issue |
|---:|---|
| 8 | The original types now clear the graph check. Their proofs remain open. |
| 2 | A matrix coercion reaches the generic `EquivLike` projection proof. |
| 16 | The finite-set types reach multiset quotient compatibility. |
| 7 | Unary quotient compatibility occurs in their types. |
| 8 | Binary quotient compatibility occurs in their types. |
| 282 | Both quotient compatibility proofs occur in their types. |

[Boundary.lean](Boundary.lean) reads the exact outstanding support types as propositions. Its theorems establish the following reductions without using the proofs of these propositions.

* The eight outstanding statements whose types clear the graph check hold jointly exactly when three statements do. Updating a complex assignment by its own value leaves the function equal to itself, the complex constants one and zero are distinct, and the affine tail reconstructs any homogeneous vector whose first coordinate is one.
* At equal type universes the generic `EquivLike` projection proof is equivalent to equality of two inverse functions of the same bijection. Pointwise agreement alone does not supply the required function equality here.
* At equal sort universes the original unary quotient compatibility proof is equivalent to `Quot.sound` for arbitrary binary relations at that universe. The binary proof is equivalent to the corresponding principle for setoids. The full historical compatibility proofs quantify over arbitrary universes and include these instances.

[Consequences.lean](Consequences.lean) derives function extensionality for ordinary types from the setoid soundness obligation by lifting evaluation at each argument. It shows that the same binary compatibility obligation implies the inverse-function, assignment and affine-tail equalities at this level. Conditional on this obligation, the eight residual statements jointly reduce to separation of complex zero and one. This conditional result adds no historical proof to the count.

These are reductions of obligations in the preserved implementation. They do not show logical independence of a theorem or exclude using another formulation. The universal recording theorem takes a checked proof as input. Membership itself supplies no proof of any remaining assumption.

## Verification

From the directory containing `ObservedReturn.zip`, run the portable standard-library checker with

```sh
python3 -B arith/check_arith.py
```

It verifies the nested archive digests, reconstructs the proof selection and graph partition, regenerates the exact combined Lean input and verifies the saved audit, index and membership logs. It checks saved evidence only.

To repeat the actual kernel check on the original workstation with the pinned earlier build and Lean 4.29.1, run

```sh
python3 -B arith/replay_arith.py
```

This command reads existing compiled modules, including Mathlib, to obtain historical declarations, exact types and computational bodies. It replays the selected dependencies into a new empty kernel environment with trust and import count zero. For each proof repair the kernel checks the historical name with the identical type and universe parameter list. The script verifies equality of the other support bodies, rejects axiom declarations and tests that a corrupted proof fails. The saved replay contains 4,589 theorem declarations, each tested by all three membership scans. See [arith-audit.json](arith-audit.json) and [arith-replay.log](arith-replay.log).

The replay uses Lean's four primitive quotient declarations. It excludes `Quot.sound`, `propext`, `Classical.choice` and all other axiom declarations. The computational definitions of Lean and Mathlib are retained. This supplement makes no claim that the rational field, real numbers, or complex numbers have been derived intrinsically from the compact-dual datum.
