# Inherited rules in the quaternion proof

The [kernel ledger](../verification/quaternions/kernel.json.gz) lists every direct edge, including constants introduced by elaboration. This table uses the first general package consumer in module dependency order, then source order. A direct use is an occurrence in the elaborated declaration. A transitive use passes through a supplier. Group numbers index the complete lists in `foundation.downstream_groups` in the [inventory](../verification/quaternions/summary.json), starting at zero.

Every row remains inherited from the locked selection. No independent replacement is claimed for any of these rules. The checks with native arithmetic and the field model absent apply to the general result. None of the rules below was disabled in that check. The [operator test](QuatDiagonal.lean) still quantifies over relations. A scalar split by the [fixed-axis comparison](QuatBasis.lean) does not remove the inherited logical rules.

The declaration names in the ledger cannot enumerate the checker's built-in operations. Lean still supplies universes, types, propositions, variables, binding, application, substitution, definitional equality, reduction, inductive checking and the kernel. The proof replay also relies on the prepared compiler and proof archive. [The development standard](../DATUM-DRIVEN-LEAN-DEVELOPMENT.md) gives the independent replacement and replay criteria.

| Supplier | Capability | First reachable from | First direct use in package | Group |
| --- | --- | --- | --- | --- |
| `And` | Conjunction | [QuatJ](QuatTurn.lean#L18) | [quat_j_congr](QuatTurn.lean#L30) | 0 |
| `And.casesOn` | Conjunction | [quat_j_total](QuatTurn.lean#L21) | [quat_j_scale](QuatTurn.lean#L51) | 1 |
| `And.imp` | Conjunction | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `And.intro` | Conjunction | [QuatJ](QuatTurn.lean#L18) | [quat_act_total](QuatAction.lean#L22) | 0 |
| `And.left` | Conjunction | [quat_j_total](QuatTurn.lean#L21) | [quat_j_congr](QuatTurn.lean#L30) | 1 |
| `And.rec` | Conjunction | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 1 |
| `And.right` | Conjunction | [quat_j_total](QuatTurn.lean#L21) | [quat_scalar](QuatAction.lean#L91) | 1 |
| `Bool` | Two-way branch | [quat_j_twice](QuatTurn.lean#L62) | Upstream only | 3 |
| `Bool.casesOn` | Two-way branch | [quat_j_twice](QuatTurn.lean#L62) | Upstream only | 3 |
| `Bool.false` | Two-way branch | [quat_j_twice](QuatTurn.lean#L62) | [quat_star_product](QuatStar.lean#L23) | 3 |
| `Bool.rec` | Two-way branch | [quat_j_twice](QuatTurn.lean#L62) | Upstream only | 3 |
| `Bool.true` | Two-way branch | [quat_j_twice](QuatTurn.lean#L62) | Upstream only | 3 |
| `Bridge` | Two-sided correspondence preserving contact | [quat_j_total](QuatTurn.lean#L21) | [quat_j_congr](QuatTurn.lean#L30) | 1 |
| `Bridge.mk` | Constructor for Bridge | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 1 |
| `Parallel` | Two-sided motion preserving direction comparisons | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `Parallel.mk` | Constructor for Parallel | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `Slide` | Parallel motion along one direction | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 4 |
| `Slide.mk` | Constructor for Slide | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 4 |
| `ag_laws` | Recovered origin, slides and additive group laws | [quat_j_total](QuatTurn.lean#L21) | [quat_compose](QuatProduct.lean#L56) | 4 |
| `ag_laws.mk` | Constructor for ag_laws | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 4 |
| `ProbeSum` | Total sum with the origin and direction laws | [QuatJ](QuatTurn.lean#L18) | Upstream only | 0 |
| `ProbeSum.mk` | Constructor for ProbeSum | [QuatJ](QuatTurn.lean#L18) | Upstream only | 0 |
| `Reversible` | Solvability of the sum for a missing addend | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 4 |
| `Reversible.mk` | Constructor for Reversible | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 4 |
| `TableAction` | Two-sided action respecting table rows | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `TableAction.mk` | Constructor for TableAction | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `Eq` | Equality and transport | [QuatJ](QuatTurn.lean#L18) | Upstream only | 0 |
| `Eq.casesOn` | Equality and transport | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 6 |
| `Eq.ndrec` | Equality and transport | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 1 |
| `Eq.rec` | Equality and transport | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 1 |
| `Eq.refl` | Equality and transport | [QuatJ](QuatTurn.lean#L18) | Upstream only | 0 |
| `Eq.symm` | Equality and transport | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 6 |
| `Exists` | Existential witness | [QuatJ](QuatTurn.lean#L18) | [quat_j_total](QuatTurn.lean#L21) | 0 |
| `Exists.casesOn` | Existential witness | [quat_j_total](QuatTurn.lean#L21) | [quat_j_congr](QuatTurn.lean#L30) | 1 |
| `Exists.elim` | Existential witness | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `Exists.imp` | Existential witness | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 6 |
| `Exists.intro` | Existential witness | [QuatJ](QuatTurn.lean#L18) | [quat_act_total](QuatAction.lean#L22) | 0 |
| `Exists.rec` | Existential witness | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 1 |
| `False` | Contradiction | [QuatJ](QuatTurn.lean#L18) | Upstream only | 0 |
| `False.elim` | Contradiction | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 6 |
| `False.rec` | Contradiction | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 6 |
| `Function.comp` | Function composition | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 1 |
| `HEq` | Heterogeneous equality | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 6 |
| `HEq.refl` | Heterogeneous equality | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 6 |
| `Iff` | Equivalence | [QuatJ](QuatTurn.lean#L18) | [quat_j_congr](QuatTurn.lean#L30) | 0 |
| `Iff.intro` | Equivalence | [QuatJ](QuatTurn.lean#L18) | [quat_j_congr](QuatTurn.lean#L30) | 0 |
| `Iff.mp` | Equivalence | [quat_j_total](QuatTurn.lean#L21) | [quat_j_congr](QuatTurn.lean#L30) | 1 |
| `Iff.mpr` | Equivalence | [quat_j_total](QuatTurn.lean#L21) | [quat_j_congr](QuatTurn.lean#L30) | 1 |
| `Iff.refl` | Equivalence | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 1 |
| `Iff.rfl` | Equivalence | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 1 |
| `Iff.symm` | Equivalence | [quat_j_total](QuatTurn.lean#L21) | [quat_j_congr](QuatTurn.lean#L30) | 1 |
| `Iff.trans` | Equivalence | [quat_j_total](QuatTurn.lean#L21) | [quat_j_congr](QuatTurn.lean#L30) | 1 |
| `Not` | Negation | [QuatJ](QuatTurn.lean#L18) | [quat_pair_unique](QuatBasis.lean#L42) | 0 |
| `Or` | Disjunction and cases | [QuatJ](QuatTurn.lean#L18) | [quat_pair_unique](QuatBasis.lean#L42) | 0 |
| `Or.casesOn` | Disjunction and cases | [quat_j_total](QuatTurn.lean#L21) | [quat_square_minus_one](QuatSphere.lean#L20) | 1 |
| `Or.elim` | Disjunction and cases | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 6 |
| `Or.imp` | Disjunction and cases | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `Or.imp_left` | Disjunction and cases | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `Or.imp_right` | Disjunction and cases | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `Or.inl` | Disjunction and cases | [QuatJ](QuatTurn.lean#L18) | [quat_pair_unique](QuatBasis.lean#L42) | 0 |
| `Or.inr` | Disjunction and cases | [QuatJ](QuatTurn.lean#L18) | Upstream only | 0 |
| `Or.rec` | Disjunction and cases | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 1 |
| `Or.resolve_left` | Disjunction and cases | [quat_j_total](QuatTurn.lean#L21) | [quat_square_minus_one](QuatSphere.lean#L20) | 7 |
| `Or.resolve_right` | Disjunction and cases | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 6 |
| `Or.symm` | Disjunction and cases | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `PUnit` | Unit type | [quat_j_twice](QuatTurn.lean#L62) | Upstream only | 3 |
| `PUnit.unit` | Unit type | [quat_j_twice](QuatTurn.lean#L62) | Upstream only | 3 |
| `Prod` | Pair | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `Prod.fst` | Pair | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `Prod.mk` | Pair | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `Prod.snd` | Pair | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `Trans` | Transitivity | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `Trans.mk` | Transitivity | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `Trans.trans` | Transitivity | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `True` | Truth | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `True.intro` | Truth | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `Unit` | Unit type | [quat_j_twice](QuatTurn.lean#L62) | Upstream only | 3 |
| `Unit.unit` | Unit type | [quat_j_twice](QuatTurn.lean#L62) | Upstream only | 3 |
| `_private.Init.Core.0.Exists.elim.match_1_1` | Elaborated logical case split | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `_private.Init.Prelude.0.Or.elim.match_1_1` | Elaborated logical case split | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 6 |
| `_private.Init.PropLemmas.0.Exists.imp.match_1_1` | Elaborated logical case split | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 6 |
| `absurd` | Contradiction | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 6 |
| `and_congr` | Logical congruence | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `exists_congr` | Logical congruence | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `forall_congr'` | Logical congruence | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `id` | Identity | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 6 |
| `imp_congr` | Logical congruence | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `imp_congr_ctx` | Logical congruence | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `imp_congr_left` | Logical congruence | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `imp_congr_right` | Logical congruence | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `instTransIff` | Equivalence transitivity | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `mt` | Contraposition | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `not_congr` | Logical congruence | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `or_congr` | Logical congruence | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 2 |
| `outParam` | Output parameter | [quat_return](QuatReturn.lean#L50) | Upstream only | 5 |
| `rfl` | Reflexivity | [quat_j_total](QuatTurn.lean#L21) | Upstream only | 1 |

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
| [QuatTurn](QuatTurn.lean) | [RHPolarSelection](../polarization/RHPolarSelection.lean), [RHNorm](../RHNorm.lean) |
| [QuatAction](QuatAction.lean) | [QuatTurn](QuatTurn.lean) |
| [QuatBasis](QuatBasis.lean) | [RHPolarAngularParts](../polar/RHPolarAngularParts.lean), [RHPolarSelection](../polarization/RHPolarSelection.lean) |
| [QuatProduct](QuatProduct.lean) | [QuatAction](QuatAction.lean) |
| [QuatConjugate](QuatConjugate.lean) | [QuatProduct](QuatProduct.lean) |
| [QuatDiagonal](QuatDiagonal.lean) | [QuatAction](QuatAction.lean) |
| [QuatSphere](QuatSphere.lean) | [QuatConjugate](QuatConjugate.lean), [QuatBasis](QuatBasis.lean) |
| [QuatNormProduct](QuatNormProduct.lean) | [QuatConjugate](QuatConjugate.lean) |
| [QuatInverse](QuatInverse.lean) | [QuatNormProduct](QuatNormProduct.lean) |
| [QuatGenerators](QuatGenerators.lean) | [QuatSphere](QuatSphere.lean), [QuatInverse](QuatInverse.lean), [QuatDiagonal](QuatDiagonal.lean) |
| [QuatRing](QuatRing.lean) | [QuatProduct](QuatProduct.lean) |
| [QuatStar](QuatStar.lean) | [QuatGenerators](QuatGenerators.lean), [QuatRing](QuatRing.lean) |
| [QuatOperatorLaws](QuatOperatorLaws.lean) | [QuatStar](QuatStar.lean) |
| [QuatDivision](QuatDivision.lean) | [QuatOperatorLaws](QuatOperatorLaws.lean) |
| [QuatFour](QuatFour.lean) | [QuatDivision](QuatDivision.lean) |
| [QuatReturn](QuatReturn.lean) | [QuatFour](QuatFour.lean) |
| [QuatModel](QuatModel.lean) | [QuatReturn](QuatReturn.lean) |
