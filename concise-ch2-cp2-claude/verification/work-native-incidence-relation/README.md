# Selection by incidence

[NativeRelationSolution.lean](NativeRelationSolution.lean) is the entrypoint. It extends the [four-family proof](../work-native-family-selection/README.md) in the independent concise copy. The complex candidate is now tested by a binary proposition. No numerical kernel value, exponent, trace, dimension or unit normalization is supplied to the selection predicate.

## The joint test

Take a variable dimension m, a pair (u,v) and its trace-shifted generator G. Let P be any binary proposition on chart coordinates. Write R(x,y) for P(Gx,Gy). The following constraints refer to the same P and G.

| Constraint | Formula |
| --- | --- |
| Match compact incidence for every pair | R(x,y) ↔ 1 + ⟨x,y⟩ = 0 |
| Mark one incidence | R(G²u + Gu,u) |
| Repeat the relation on every pair | R(Gx,Gy) ↔ R(x,y) |

[The first two rows together](NativeRelationDimension.lean) force **m = 2**. A vector killed by G cannot be distinguished from zero by the pullback. Every nonzero vector has a probe that distinguishes it from zero in compact incidence. This forces a trivial null space. At the marked incidence the real and skew parts of the overlap force the moved anchor to have unit length and the generator to have zero trace. The earlier dimension argument now applies. R holds on the entire line G²u + tGu against u, and fails at the origin against u.

[All three rows together](NativeRelationRecovery.lean) characterize exactly the previously selected joint pairs and force P to be compact incidence. The unit anchor, isometry and admission on both signs follow. In particular the entering relation is unique for a successful pair. The proof gives a two-sided inverse −G through the earlier joint result.

## Recovering numerical content

For a fixed pair x,y, vary a scalar t and observe whether P(tx,y) holds. The [rescaling lemma](NativeRelationIsometry.lean) proves that at most one scalar a can satisfy P(tx,y) ↔ 1 + ta = 0 for every t. For a nonzero a the probe −1/a identifies it. If the proposition always fails the value is zero. The matching law supplies existence for the returned relation. With repetition, the entering relation also recovers the overlap.

This argument uses the constructed scalar field and its inverse operation. [Decodes](NativeRelationRecovery.lean) determines the overlap relative to that field. The signed profile functions in `Renders` still specify how to turn this overlap into the two numerical kernels. The proof of the incidence implication uses lemmas from the earlier profile development. No numerical profile equality is assumed in `First` or `Stable`.

## What fails when a constraint is dropped

[Lean counterexamples](NativeRelationControls.lean) keep all remaining tests fixed.

* Omitting the marked incidence admits dimension zero with an empty relation.
* Omitting matching admits dimension one. Multiplication by i preserves the nonzero-overlap proposition, which distinguishes the marked point from the origin.
* Omitting repetition allows a nonunit anchor in dimension two. The dimension conclusion still holds.

## Scope and verification

[Four families, history and uniqueness](NativeRelationSolution.lean) give the same survivor for either complex test, with or without repetition. The other three branches use the earlier native sampling exclusions. The relation equations are equivalent to the previous equations on the fixed signed model. Every generated admitted input reproduces the tests on the zero set of the solution's own compact kernel. Every prepared history also carries the earlier six pairs and the numerical sampling certificates.

The search class, scalar construction, incidence law, generator and marked incidence remain specified. The test does not derive that incidence from writability alone. Encoding the whole implication inside the solution remains open. The unique object is a signed family on the given domain. The theorem allows distinct presenting pairs and moving states.

From the concise root run `python3 -B verification/work-native-incidence-relation/check_entrypoint.py --rebuild`. The check verifies the earlier checkpoint, builds all five new modules in an empty local artifact directory with pinned dependencies and compares the [axiom inventory](core-owners.json). It counts 54 declarations including 40 theorem entries with generated auxiliaries. There are no Mathlib or Drk imports in the native closure. The main proofs depend on `propext`, `Quot.sound` and `Classical.choice`.
