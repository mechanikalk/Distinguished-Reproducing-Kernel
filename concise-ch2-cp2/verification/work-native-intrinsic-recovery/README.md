# Joint recovery from incidence

For a relation Q on points with three marks e, f, i, [three conditional proof obligations](NativeLocalDirect.lean#L16) force [all 17 interpreted statements](NativeLocalMeaning.lean#L15). Lean verifies this implication with an empty axiom list. [The existence and uniqueness theorem](NativeLocalSolution.lean#L44) realizes the conditions and identifies every marked solution up to a unique incidence isomorphism. This second proof uses the earlier completed scalar construction.

## How the conditions interact

A repair of address n means that if its statement is true, there is a list of other true addresses from which the [local checker](NativeLocalCheck.lean) accepts the single instruction n. The [table](NativeLocalTable.lean#L12) fixes which premises that instruction requires. The proof obligations apply to the specified meanings. They quantify over truths of those meanings, even when truth is undecidable.

| Address | If this holds | Its repair requires |
| --- | --- | --- |
| 15 | A fork, two distinct points with a common incident point | Grid tests, diagonal transversality, rise, shear and reflection |
| 1 | The grid tests | Point ground, including rectangle exclusion and the drawing and limit tests |
| 14 | No rectangle, meaning two distinct points cannot have two distinct common neighbors | Separation of nonempty rows, the five tests in row 15, projection and sparse sequence tests |

A rectangle would exhibit a fork. The repair of 15 would give the grid tests. The repair of 1 would then give point ground, contradicting the rectangle. Hence 14 is true. Its repair supplies all eight tests. They yield a fork directly, and another use of the grid repair recovers the full point tests. The sparse convergence test and the conjugation clause from the point tests together supply the cluster conditions. [Three.full](NativeLocalDirect.lean#L110) concludes that exactly addresses 0 through 16 hold. This reasoning needs no external candidate space, starting fact, decision on the existence of a fork or assumption that reality realizes a solution.

[The equivalence theorem](NativeLocalDirect.lean#L128) identifies the three obligations with both the 17 single repairs and the exact support equation. The [rule validity proof](NativeLocalRecovery.lean) works on arbitrary relations and marks. The [abstract table](NativeLocalTable.lean) still admits the empty assignment. [A separate argument](NativeLocalMeaning.lean#L42) excludes it in the interpreted equation because distinct equal nonempty rows would exhibit a fork.

The [counterexamples](NativeLocalIndependence.lean) show that each of these three conditional obligations is necessary when the other two are retained. The relation of inequality on four points fails the fork repair. The empty relation on four points fails the rectangle-exclusion repair. A duplicated corner fails the grid repair. In both four-point controls the retained implications hold vacuously. The duplicated corner has a genuine fork repair. These controls concern the chosen three obligations. They leave open the possibility of a different, shorter presentation.

The independent [Boolean check](three.json) enumerates all 131,072 assignments. The three reverse implications alone leave 25,216 assignments. Adding the specified geometric implications used in the proof leaves only the full assignment. The counts refer to truth assignments, which need not come from actual geometries. The [ledger](ledger.json) also records forward closure, single omissions, and minimal generating sets for the finite rules.

## Which operations follow directly

The direct algebra uses the pencil motions, polarity-compatible reflection and projection. It uses rectangle exclusion for reversing an inverse. These conditions follow from the three repairs. The proofs below have empty Lean axiom lists.

* [Division and inversion](NativeLocalInverse.lean#L24) use projection to solve x·y = z uniquely on the marked axis for nonzero x. [Two chord steps](NativeLocalInverse.lean#L127) prove x·(y·b) = b whenever x·y = 1. This gives y·x = 1 and uniqueness from either side without invoking associativity.
* [Pairing](NativeLocalValues.lean#L37) has a unique value. On the marked axis its diagonal vanishes exactly at the origin. The extension to arbitrary points in two coordinates still uses the completed scalar model.
* [Quadrance and spread](NativeLocalDirect.lean#L91) exist exactly where the denominator is nonzero. For both signs they are individually unique and sum to the marked unit. This includes no assertion of a defined normalized value at a zero denominator.
* [Integer readings](NativeLocalMeaning.lean#L115) agree with the prior arithmetic on codes. The grammar still uses natural and signed integer constructors. The proof of agreement refers to the arithmetic being compared.

## Geometry, selection and storage

[LocalData](NativeLocalQuotient.lean#L17) omits separation. It still recovers a marked chart on all realized incidence rows. [Every presentation](NativeLocalFactor.lean#L61) of these local tests has exactly one surjection onto each marked solution preserving the marks and preserving and reflecting incidence. Its fibres are exactly the equal rows. On the original points, [row separation, rectangle exclusion and marked rigidity](NativeLocalRigidity.lean) are equivalent under the local tests. The [duplicated corner](NativeLocalCloneControl.lean) shows why a restriction on representatives matters.

[Selection](NativeLocalSelection.lean#L43) recovers complex dimension two in the [specified four-family search](../work-native-family-selection/NativeFourFamilySearch.lean). The complex branch uses the three repairs and common secant observations. The real, quaternionic and octonionic branches retain their prescribed convolution tests. The earlier selection theorem is reused for this corollary. The direct recovery argument does not invoke that search.

The [history](NativeLocalSolution.lean#L22) retains the three previous archives and adds 37 registers for a table, 18 questions and 18 proof traces. At every instant [readback](NativeLocalReadback.lean) checks the traces and recovers each missing address through one instruction. For each ordered sign pair the marked geometry determines the two observed operations. It permits both signs independently. For a given accepted pair, initial cells and the prescribed proof generator, the history is unique. Two imaginary marks remain available at a moving frame. The negative operation is on the algebraic chart. Restriction to its open ball remains outside this proof.

## Reproducing the checks

Run from this directory with the recorded Lean 4.29.1 installation.

```sh
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
python3 -B check_theorems.py
python3 -B check_ledger.py
python3 -B check_three.py
```

The rebuild compiles all 29 new modules in an empty directory against pinned earlier artifacts. It repeats the [Lean inventory](LocalAxioms.lean) and compares the result. Of [224 explicit theorems](theorems.json), 89 have empty axiom lists. The [declaration inventory](core-owners.json) includes 469 entries, 285 of them theorem entries including generated ones. It rejects owned axioms, admissions, unexpected axiom dependencies and Mathlib or Drk imports. The older integrated target lies outside this audit.

The direct inverse, axis norm and measurement paths avoid the completed model and all 12 tested arithmetic and order operations on Nat and Int. Natural indices and signed literal syntax remain. The enumeration of all 17 conclusions uses natural order. An empty axiom report is relative to Lean's type theory. It does not remove the checker, the chosen meanings or the recovery obligations. Existence, geometric rigidity, full anisotropy, the point group and the stored histories still use the previous mathematical construction and standard Lean axioms. The complete development does not establish an axiom-free foundation.
