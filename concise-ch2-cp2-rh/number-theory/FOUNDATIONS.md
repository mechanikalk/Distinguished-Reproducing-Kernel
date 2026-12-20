# Inherited rules in the count proof

The [kernel ledger](../verification/number-theory/kernel.json.gz) lists every direct edge, including constants introduced by elaboration. This table uses the first general package consumer in module dependency order, then source order. A direct use is an occurrence in the elaborated declaration. A transitive use passes through a supplier. Group numbers index the complete lists in `foundation.downstream_groups` in the [inventory](../verification/number-theory/summary.json), starting at zero.

Every row remains inherited from the locked selection. No independent replacement is claimed for any of these rules. The checks with native arithmetic and the field model absent apply to the general result. None of the rules below was disabled in that check. In particular, [row descent](CountGaussian.lean#L19) and [factor records](CountFactors.lean#L49) still use predicate quantification. They do not remove the underlying logical rules.

The declaration names in the ledger cannot enumerate the checker's built-in operations. Lean still supplies universes, types, propositions, variables, binding, application, substitution, definitional equality, reduction, inductive checking and the kernel. The proof replay also relies on the prepared compiler and proof archive. [The development standard](../DATUM-DRIVEN-LEAN-DEVELOPMENT.md) gives the independent replacement and replay criteria.

| Supplier | Capability | First reachable from | First direct use in package | Group |
| --- | --- | --- | --- | --- |
| `And` | Conjunction | [row_count_descent](CountGaussian.lean#L19) | [row_count_descent](CountGaussian.lean#L19) | 0 |
| `And.casesOn` | Conjunction | [row_count_descent](CountGaussian.lean#L19) | [row_count_descent](CountGaussian.lean#L19) | 1 |
| `And.imp` | Conjunction | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `And.intro` | Conjunction | [row_count_descent](CountGaussian.lean#L19) | [row_count_descent](CountGaussian.lean#L19) | 0 |
| `And.left` | Conjunction | [row_count_descent](CountGaussian.lean#L19) | [row_euclidean_generator](CountGaussian.lean#L45) | 3 |
| `And.rec` | Conjunction | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 1 |
| `And.right` | Conjunction | [row_count_descent](CountGaussian.lean#L19) | [row_count_descent](CountGaussian.lean#L19) | 3 |
| `Bool` | Two-way branch | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Bool.casesOn` | Two-way branch | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Bool.false` | Two-way branch | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Bool.rec` | Two-way branch | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Bool.true` | Two-way branch | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Bridge` | Two-sided correspondence preserving contact | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 5 |
| `Bridge.mk` | Constructor for Bridge | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 5 |
| `Parallel` | Two-sided motion preserving direction comparisons | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `Parallel.mk` | Constructor for Parallel | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `Slide` | Parallel motion along one direction | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `Slide.mk` | Constructor for Slide | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `ag_laws` | Recovered origin, slides and additive group laws | [row_count_descent](CountGaussian.lean#L19) | [cd_diff](CountDivisibility.lean#L65) | 2 |
| `ag_laws.mk` | Constructor for ag_laws | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `ProbeSum` | Total sum with the origin and direction laws | [row_count_descent](CountGaussian.lean#L19) | [count_prime_classes](CountClass.lean#L56) | 6 |
| `ProbeSum.mk` | Constructor for ProbeSum | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 6 |
| `Reversible` | Solvability of the sum for a missing addend | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `Reversible.mk` | Constructor for Reversible | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `TableAction` | Two-sided action respecting table rows | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `TableAction.mk` | Constructor for TableAction | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Eq` | Equality and transport | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 7 |
| `Eq.casesOn` | Equality and transport | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 8 |
| `Eq.ndrec` | Equality and transport | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 5 |
| `Eq.rec` | Equality and transport | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 5 |
| `Eq.refl` | Equality and transport | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 7 |
| `Eq.symm` | Equality and transport | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 8 |
| `Exists` | Existential witness | [row_count_descent](CountGaussian.lean#L19) | [row_count_descent](CountGaussian.lean#L19) | 9 |
| `Exists.casesOn` | Existential witness | [row_count_descent](CountGaussian.lean#L19) | [row_count_descent](CountGaussian.lean#L19) | 1 |
| `Exists.elim` | Existential witness | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Exists.imp` | Existential witness | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 8 |
| `Exists.intro` | Existential witness | [row_count_descent](CountGaussian.lean#L19) | [row_count_descent](CountGaussian.lean#L19) | 9 |
| `Exists.rec` | Existential witness | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 1 |
| `False` | Contradiction | [row_count_descent](CountGaussian.lean#L19) | [row_prime_alternative](CountGaussian.lean#L69) | 10 |
| `False.elim` | Contradiction | [row_count_descent](CountGaussian.lean#L19) | [row_count_descent](CountGaussian.lean#L19) | 8 |
| `False.rec` | Contradiction | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 8 |
| `Function.comp` | Function composition | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 5 |
| `HEq` | Heterogeneous equality | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 8 |
| `HEq.refl` | Heterogeneous equality | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 8 |
| `Iff` | Equivalence | [row_count_descent](CountGaussian.lean#L19) | [row_prime_product_iff](CountGaussian.lean#L89) | 0 |
| `Iff.intro` | Equivalence | [row_count_descent](CountGaussian.lean#L19) | [row_prime_product_iff](CountGaussian.lean#L89) | 0 |
| `Iff.mp` | Equivalence | [row_count_descent](CountGaussian.lean#L19) | [row_count_descent](CountGaussian.lean#L19) | 5 |
| `Iff.mpr` | Equivalence | [row_count_descent](CountGaussian.lean#L19) | [row_prime_alternative](CountGaussian.lean#L69) | 5 |
| `Iff.refl` | Equivalence | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 5 |
| `Iff.rfl` | Equivalence | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 5 |
| `Iff.symm` | Equivalence | [row_count_descent](CountGaussian.lean#L19) | [count_agreement](CountAgreement.lean#L168) | 5 |
| `Iff.trans` | Equivalence | [row_count_descent](CountGaussian.lean#L19) | [count_agreement](CountAgreement.lean#L168) | 5 |
| `Not` | Negation | [row_count_descent](CountGaussian.lean#L19) | [row_count_descent](CountGaussian.lean#L19) | 10 |
| `Or` | Disjunction and cases | [row_count_descent](CountGaussian.lean#L19) | [row_count_descent](CountGaussian.lean#L19) | 10 |
| `Or.casesOn` | Disjunction and cases | [row_count_descent](CountGaussian.lean#L19) | [row_count_descent](CountGaussian.lean#L19) | 5 |
| `Or.elim` | Disjunction and cases | [row_count_descent](CountGaussian.lean#L19) | [cd_drop](CountDivisibility.lean#L82) | 8 |
| `Or.imp` | Disjunction and cases | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `Or.imp_left` | Disjunction and cases | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Or.imp_right` | Disjunction and cases | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Or.inl` | Disjunction and cases | [row_count_descent](CountGaussian.lean#L19) | [row_euclidean_generator](CountGaussian.lean#L45) | 10 |
| `Or.inr` | Disjunction and cases | [row_count_descent](CountGaussian.lean#L19) | [row_prime_alternative](CountGaussian.lean#L69) | 10 |
| `Or.rec` | Disjunction and cases | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 5 |
| `Or.resolve_left` | Disjunction and cases | [row_count_descent](CountGaussian.lean#L19) | [row_count_descent](CountGaussian.lean#L19) | 11 |
| `Or.resolve_right` | Disjunction and cases | [row_count_descent](CountGaussian.lean#L19) | [multiplicity_support](CountMultiplicity.lean#L19) | 8 |
| `Or.symm` | Disjunction and cases | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `PUnit` | Unit type | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `PUnit.unit` | Unit type | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Prod` | Pair | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Prod.fst` | Pair | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Prod.mk` | Pair | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Prod.snd` | Pair | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Trans` | Transitivity | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Trans.mk` | Transitivity | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Trans.trans` | Transitivity | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `True` | Truth | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `True.intro` | Truth | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Unit` | Unit type | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `Unit.unit` | Unit type | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `_private.Init.Core.0.Exists.elim.match_1_1` | Elaborated logical case split | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `_private.Init.Prelude.0.Or.elim.match_1_1` | Elaborated logical case split | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 8 |
| `_private.Init.PropLemmas.0.Exists.imp.match_1_1` | Elaborated logical case split | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 8 |
| `absurd` | Contradiction | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 8 |
| `and_congr` | Logical congruence | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `exists_congr` | Logical congruence | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `forall_congr'` | Logical congruence | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `id` | Identity | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 8 |
| `imp_congr` | Logical congruence | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `imp_congr_ctx` | Logical congruence | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `imp_congr_left` | Logical congruence | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `imp_congr_right` | Logical congruence | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `instTransIff` | Equivalence transitivity | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `mt` | Contraposition | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `not_congr` | Logical congruence | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `or_congr` | Logical congruence | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 2 |
| `outParam` | Output parameter | [count_return](CountReturn.lean#L28) | Upstream only | 4 |
| `rfl` | Reflexivity | [row_count_descent](CountGaussian.lean#L19) | Upstream only | 5 |

## Generated recursors

The kernel creates each of the following when adding the corresponding inductive declaration. These names are absent from the direct dependency lists in the replay input. Their presence in the environment follows from adding the type. The checker compares this set with the selection baseline.

- `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.rec`
- `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel.rec`
- `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide.rec`
- `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.ag_laws.rec`
- `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.rec`
- `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Reversible.rec`
- `Concise.NativeIncidenceDiagram.LocalBook.Profile.TableAction.rec`
- `HEq.rec`
- `Iff.rec`
- `PUnit.rec`
- `Prod.rec`
- `Trans.rec`
- `True.rec`

## Direct source imports

Each module links to its declared suppliers. Following these links gives the source import graph. The kernel ledger tracks actual dependencies of individual statements and proofs. Imported declarations can remain unused. The dependency table above covers the general proof. This source table also includes the separate closed example.

| Module | Imports |
| --- | --- |
| [CountGaussian](CountGaussian.lean) | [RHGCD](../RHGCD.lean) |
| [CountDivisibility](CountDivisibility.lean) | [CountGaussian](CountGaussian.lean), [RHBounds](../RHBounds.lean) |
| [CountEuclid](CountEuclid.lean) | [CountDivisibility](CountDivisibility.lean) |
| [CountImages](CountImages.lean) | [CountEuclid](CountEuclid.lean) |
| [CountResidue](CountResidue.lean) | [RHGCD](../RHGCD.lean), [RHRound](../RHRound.lean), [RHDescent](../RHDescent.lean) |
| [CountPrimes](CountPrimes.lean) | [CountEuclid](CountEuclid.lean), [CountResidue](CountResidue.lean) |
| [CountTally](CountTally.lean) | [CountImages](CountImages.lean), [CountPrimes](CountPrimes.lean) |
| [CountFactors](CountFactors.lean) | [CountTally](CountTally.lean) |
| [CountMultiplicity](CountMultiplicity.lean) | [CountFactors](CountFactors.lean) |
| [CountExponent](CountExponent.lean) | [CountMultiplicity](CountMultiplicity.lean) |
| [CountLength](CountLength.lean) | [CountExponent](CountExponent.lean) |
| [CountDivisorRead](CountDivisorRead.lean) | [CountPrimes](CountPrimes.lean) |
| [CountBezout](CountBezout.lean) | [CountEuclid](CountEuclid.lean) |
| [CountInverse](CountInverse.lean) | [CountBezout](CountBezout.lean), [CountResidue](CountResidue.lean) |
| [CountTotient](CountTotient.lean) | [CountDivisorRead](CountDivisorRead.lean), [CountInverse](CountInverse.lean) |
| [CountOdd](CountOdd.lean) | [CountDivisibility](CountDivisibility.lean) |
| [CountAgreement](CountAgreement.lean) | [CountLength](CountLength.lean), [CountTotient](CountTotient.lean), [CountOdd](CountOdd.lean) |
| [CountQuadratic](CountQuadratic.lean) | [CountEuclid](CountEuclid.lean), [RHPrimeFive](../RHPrimeFive.lean) |
| [CountProgression](CountProgression.lean) | [CountQuadratic](CountQuadratic.lean), [CountResidue](CountResidue.lean) |
| [CountRoot](CountRoot.lean) | [CountProgression](CountProgression.lean), [CountInverse](CountInverse.lean), [RHPrimeStar](../RHPrimeStar.lean) |
| [CountFixedRoot](CountFixedRoot.lean) | [CountRoot](CountRoot.lean) |
| [CountCRT](CountCRT.lean) | [CountFixedRoot](CountFixedRoot.lean) |
| [CountPartner](CountPartner.lean) | [CountOdd](CountOdd.lean), [CountFixedRoot](CountFixedRoot.lean) |
| [CountPairing](CountPairing.lean) | [CountPartner](CountPartner.lean) |
| [CountClass](CountClass.lean) | [CountPairing](CountPairing.lean) |
| [CountFactorLaws](CountFactorLaws.lean) | [CountLength](CountLength.lean), [CountClass](CountClass.lean) |
| [CountField](CountField.lean) | [RHZonalRational](../RHZonalRational.lean) |
| [CountGrid](CountGrid.lean) | [RHNorm](../RHNorm.lean) |
| [CountInfinitude](CountInfinitude.lean) | [CountPrimes](CountPrimes.lean) |
| [CountTower](CountTower.lean) | [CountGrid](CountGrid.lean), [CountField](CountField.lean) |
| [CountLaws](CountLaws.lean) | [CountTower](CountTower.lean), [CountInfinitude](CountInfinitude.lean), [CountImages](CountImages.lean), [CountProgression](CountProgression.lean) |
| [CountRemainderLaws](CountRemainderLaws.lean) | [CountCRT](CountCRT.lean), [CountProgression](CountProgression.lean) |
| [CountNormFactors](CountNormFactors.lean) | [CountMultiplicity](CountMultiplicity.lean), [CountClass](CountClass.lean) |
| [CountSquareLaws](CountSquareLaws.lean) | [CountNormFactors](CountNormFactors.lean) |
| [CountReturn](CountReturn.lean) | [RHPolarSelection](../polarization/RHPolarSelection.lean), [CountLaws](CountLaws.lean), [CountFactorLaws](CountFactorLaws.lean), [CountRemainderLaws](CountRemainderLaws.lean), [CountSquareLaws](CountSquareLaws.lean), [CountAgreement](CountAgreement.lean) |
| [CountModel](CountModel.lean) | [CountReturn](CountReturn.lean) |
