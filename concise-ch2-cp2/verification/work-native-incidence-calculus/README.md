# Simultaneous selection by compact incidence

[NativeIncidenceCalculus.lean](NativeIncidenceCalculus.lean) extends the [incidence argument](../work-native-incidence-relation/README.md) in the separate concise copy. The main result is a classification. The 40 simultaneous rules on 30 propositions admit seven fixed truth assignments. Exactly one agrees with a single geometric interpretation. All 30 claims hold in that assignment.

## Which constraints do the work?

For each address, one [update](NativeGateUpdate.lean) takes the disjunction over all rules with that conclusion. Each rule reads the conjunction of its premises from the same input assignment. No premises are held fixed in this experiment. Addresses outside 0 through 29 necessarily return false.

[Lean proves exhaustiveness](NativeSevenAssignments.lean) by showing that three entries determine every fixed assignment. The code below gives the bits for matching compact incidence, unit length of the moved anchor, and zero pair trace, in that order. The code 010 cannot extend to a fixed assignment. The [complete inventory](claims.json) gives every true address.

| Code | True claims | A | B | C |
| --- | ---: | --- | --- | --- |
| 000 | 0 | fail | fail | pass |
| 001 | 3 | fail | fail | pass |
| 011 | 17 | pass | pass | fail |
| 100 | 13 | fail | fail | pass |
| 101 | 17 | fail | pass | pass |
| 110 | 17 | pass | fail | pass |
| 111 | 30 | pass | pass | pass |

A geometric interpretation assigns **one** dimension m, pair (u,v) and binary relation P to all claims. A report agrees with that interpretation exactly when, at every address, the bit is true if and only if the interpreted proposition holds. Three checks follow directly from the meanings of five addresses.

* **A** requires m ≠ 0 or m ≠ 1. A single dimension cannot equal both.
* **B** requires m ≠ 1 or m ≤ 2. Dimension one satisfies the upper bound.
* **C** specializes a universal incidence along G²u + tGu to the point at t = 1. This is the compact incidence at address 3, distinct from the pullback test at address 1.

[NativeJointConsistency.lean](NativeJointConsistency.lean) proves that on fixed assignments these checks together are equivalent to geometric realizability. Each pair also admits one other assignment. For example, 011 asserts incidence at every slope and denies it at slope one. The [three-claim cycle](NativeCycleControls.lean) in 001 shows why merely discarding the empty assignment still leaves spurious solutions. The [existence proof](NativeGeometricFixedClaims.lean) supplies a realization for the survivor. Uniqueness here concerns truth values. Different pairs can present the same solution.

## From incidence to checked implications

Write G for the trace-shifted generator and R(x,y) for P(Gx,Gy). The three original tests are matching R(x,y) ↔ 1 + ⟨x,y⟩ = 0 for all x,y, a mark R(G²u + Gu,u), and repetition R(Gx,Gy) ↔ R(x,y) for all x,y. The [interpretation and rule table](NativeIncidenceClaims.lean) cover these tests, rank, trace, normalization, inversion, decoding and both signs. Lean verifies the individual [mark](NativeMarkRules.lean), [rank](NativeRankRules.lean), [return and converse](NativeReturnRules.lean) implications for arbitrary m,u,v,P.

[Proof synthesis](NativeClosureSynthesis.lean) computes consequences of a finite implication table. [Replay](NativeClosureProof.lean) checks that every premise is already available and that the reported closure includes all enabled consequences. The [three checked derivations](NativeIncidenceClosure.lean) have the following sizes.

| Initial claims | Steps | Total | Consequences |
| --- | ---: | ---: | --- |
| Matching and mark | 17 | 19 | Dimension two, with unit length of u still undecided by these rules |
| Matching, mark and repetition | 27 | 30 | All claims |
| Joint admission with normalization and trace balance, and P equal to compact incidence | 28 | 30 | All claims |

For each claim in turn, [recovery](NativeClaimRecovery.lean) deletes its address and derives it in one step from the remaining 29. The empty list of premises has empty least closure. This separates mutual recovery from a derivation with no premises.

More generally, recovery requires a model in which each true claim follows from a finite list of other truths in every model of the rules. Lean proves that this is equivalent to the three original tests on the geometric interpretation. Recovery is invariant under any change of rules preserving the collection of models. The number of fixed assignments is specific to this update. As a [control](NativePresentationControl.lean), adding self-implications leaves every model unchanged and makes the weaker requirement of a producing rule admit even a zero-dimensional example. Recovery still rejects that example.

## Arithmetic and proof records in the solution

The [plane operations](NativePlaneArithmetic.lean) use incidence, equality, logic and two frame marks. A diagonal comparison defines addition. Radial alignment of (1,b) with (a,c) defines c = ab. Subtraction reverses addition, and inversion requires the product to equal the unit mark. [Powers and Boolean operations](NativePlanePowers.lean) use iteration and the formulas ab and a+b−ab on bits. The [pairing](NativePlaneOverlap.lean) is anisotropic, and each nonzero axis point has a unique two-sided inverse. [Point addition](NativePlaneAddition.lean) agrees in every frame. The chart uses the current direction and partner on the compact zero set of the signed solution. The [signed kernels](NativePlaneKernels.lean) still use the specified numerical profiles.

Each [prepared history](NativeMovingCalculus.lean) has 67 additional registers. They hold one table, three questions with their proofs, and 30 deletion questions with their proofs. The geometric numeral test reads the table and deletion records. The original rows project back unchanged throughout the orbit. The earlier six proof pairs and indexed numerical samples are preserved.

[Selection](NativeArchiveSearch.lean) uses stored derivations for the complex branch and stored numerical witnesses for the other branches. Only complex dimension two survives the [specified four-family comparison](../work-native-family-selection/README.md). [The signed equations](NativeSelfSelection.lean) take recoverability as the test and return a decoded overlap. They have a unique solution family on each specified register domain. The states of that family can move.

## Foundation boundary

The 30 propositions form a finite language. The derivations concern that language. Lean supplies the proof that each implication is sound under its interpretation. The constructed Gaussian Cauchy scalars, chart class, generator, interpretation of incidence, signed profile law, comparison class, natural-number syntax and register preparation remain in the construction. The proof does not generate the archive from an arbitrary unprepared state or internalize every Lean theorem. [Foundation inventory](foundation-progress.json) records these limits.

## Verification

Run from the root of the independent concise copy.

```sh
python3 -B verification/work-native-incidence-calculus/check_entrypoint.py
python3 -B verification/work-native-incidence-calculus/check_entrypoint.py --rebuild
python3 -B verification/work-native-incidence-calculus/check_inventory.py
python3 -B verification/work-native-incidence-calculus/check_codes.py
```

The rebuild starts with an empty local artifact directory for all 34 new mathematical modules, retains pinned earlier dependencies, checks dependency resolution and compares a fresh [axiom inventory](core-owners.json). It covers 710 declarations including 465 theorem entries, counting generated auxiliaries. There are no new axioms or admitted proofs. The native import closure excludes Mathlib and Drk. The main results depend on Lean's `propext`, `Quot.sound` and `Classical.choice`.

The [collector](IncidenceCalculusAxioms.lean) checks transitive proof dependencies for rule validity, forced inputs, the equivalence with recovery, and four-family selection. It excludes 15 named earlier aggregate theorems at those four roots. It also requires the selection proof to use stored sampling, the decoded proof semantics, the least-closure theorem and rule validity. The full signed history uses previous solution theorems. Independent [reviews](reviews) cover all 34 sources.

One inherited hash changed after the preceding checkpoint. The file is Finder metadata at `v2/papers/no-free-parameters/.DS_Store`. The [new checkpoint](checkpoint.json) records both digests and pins the observed version. The previous checkpoint and its review retain their original digests, so rechecking those snapshots directly against the current tree will flag this file. Every inherited proof, source and build hash matched.
