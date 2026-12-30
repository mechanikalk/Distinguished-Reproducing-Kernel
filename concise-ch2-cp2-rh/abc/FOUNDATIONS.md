# Inherited rules in the abc proof

The [kernel ledger](../verification/abc/kernel.json.gz) lists every direct edge, including constants introduced by elaboration. This table uses the first general package consumer in module dependency order, then source order. A direct use is an occurrence in the elaborated declaration. A transitive use passes through a supplier. Group numbers index the complete lists in `foundation.downstream_groups` in the [inventory](../verification/abc/summary.json), starting at zero.

Every row remains inherited from the locked selection. No independent replacement is claimed for any of these rules. The checks with native arithmetic and the field model absent apply to the general result. None of the rules below was disabled in that check. In particular, [row descent](../number-theory/CountGaussian.lean#L19) and [factor records](../number-theory/CountFactors.lean#L49) still use predicate quantification. They do not remove the underlying logical rules.

The declaration names in the ledger cannot enumerate the checker's built-in operations. Lean still supplies universes, types, propositions, variables, binding, application, substitution, definitional equality, reduction, inductive checking and the kernel. The proof replay also relies on the prepared compiler and proof archive. [The development standard](../DATUM-DRIVEN-LEAN-DEVELOPMENT.md) gives the independent replacement and replay criteria.

| Supplier | Capability | First reachable from | First direct use in package | Group |
| --- | --- | --- | --- | --- |
| `And` | Conjunction | [abc_power_count](AbcPowers.lean#L16) | [abc_power](AbcPowers.lean#L24) | 0 |
| `And.casesOn` | Conjunction | [abc_power_count](AbcPowers.lean#L16) | [abc_power](AbcPowers.lean#L24) | 1 |
| `And.imp` | Conjunction | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `And.intro` | Conjunction | [abc_power_count](AbcPowers.lean#L16) | [abc_power](AbcPowers.lean#L24) | 0 |
| `And.left` | Conjunction | [abc_power_count](AbcPowers.lean#L16) | [abc_prime_equal](AbcRadical.lean#L30) | 3 |
| `And.rec` | Conjunction | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 1 |
| `And.right` | Conjunction | [abc_power_count](AbcPowers.lean#L16) | [abc_power_count](AbcPowers.lean#L16) | 4 |
| `Bool` | Two-way branch | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Bool.casesOn` | Two-way branch | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Bool.false` | Two-way branch | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Bool.rec` | Two-way branch | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Bool.true` | Two-way branch | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Bridge` | Two-sided correspondence preserving contact | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 6 |
| `Bridge.mk` | Constructor for Bridge | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 6 |
| `Parallel` | Two-sided motion preserving direction comparisons | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `Parallel.mk` | Constructor for Parallel | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `Slide` | Parallel motion along one direction | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `Slide.mk` | Constructor for Slide | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `ag_laws` | Recovered origin, slides and additive group laws | [abc_power_count](AbcPowers.lean#L16) | [abc_growth](AbcGrowth.lean#L19) | 2 |
| `ag_laws.mk` | Constructor for ag_laws | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `ProbeSum` | Total sum with the origin and direction laws | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 7 |
| `ProbeSum.mk` | Constructor for ProbeSum | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 7 |
| `Reversible` | Solvability of the sum for a missing addend | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `Reversible.mk` | Constructor for Reversible | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `TableAction` | Two-sided action respecting table rows | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `TableAction.mk` | Constructor for TableAction | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Eq` | Equality and transport | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 8 |
| `Eq.casesOn` | Equality and transport | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 9 |
| `Eq.ndrec` | Equality and transport | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 6 |
| `Eq.rec` | Equality and transport | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 6 |
| `Eq.refl` | Equality and transport | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 8 |
| `Eq.symm` | Equality and transport | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 9 |
| `Exists` | Existential witness | [abc_power_count](AbcPowers.lean#L16) | [abc_power](AbcPowers.lean#L24) | 8 |
| `Exists.casesOn` | Existential witness | [abc_power_count](AbcPowers.lean#L16) | [abc_power](AbcPowers.lean#L24) | 10 |
| `Exists.elim` | Existential witness | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Exists.imp` | Existential witness | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 9 |
| `Exists.intro` | Existential witness | [abc_power_count](AbcPowers.lean#L16) | [abc_power](AbcPowers.lean#L24) | 8 |
| `Exists.rec` | Existential witness | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 10 |
| `False` | Contradiction | [abc_power_count](AbcPowers.lean#L16) | [abc_extract](AbcExtract.lean#L19) | 0 |
| `False.elim` | Contradiction | [abc_power_count](AbcPowers.lean#L16) | [abc_indicator_exists](AbcRadical.lean#L36) | 9 |
| `False.rec` | Contradiction | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 9 |
| `Function.comp` | Function composition | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 11 |
| `HEq` | Heterogeneous equality | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 9 |
| `HEq.refl` | Heterogeneous equality | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 9 |
| `Iff` | Equivalence | [abc_power_count](AbcPowers.lean#L16) | [AbcRadical](AbcRadical.lean#L18) | 8 |
| `Iff.intro` | Equivalence | [abc_power_count](AbcPowers.lean#L16) | [abc_indicator_radical](AbcRadical.lean#L73) | 8 |
| `Iff.mp` | Equivalence | [abc_power_count](AbcPowers.lean#L16) | [abc_power_mono](AbcPowers.lean#L50) | 11 |
| `Iff.mpr` | Equivalence | [abc_power_count](AbcPowers.lean#L16) | [abc_power_mono](AbcPowers.lean#L50) | 11 |
| `Iff.refl` | Equivalence | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 12 |
| `Iff.rfl` | Equivalence | [abc_power_count](AbcPowers.lean#L16) | [abc_support_laws](AbcSupport.lean#L167) | 12 |
| `Iff.symm` | Equivalence | [abc_power_count](AbcPowers.lean#L16) | [abc_repeat_test](AbcRepeat.lean#L55) | 11 |
| `Iff.trans` | Equivalence | [abc_power_count](AbcPowers.lean#L16) | [abc_repeat_test](AbcRepeat.lean#L55) | 11 |
| `Not` | Negation | [abc_power_count](AbcPowers.lean#L16) | [abc_power](AbcPowers.lean#L24) | 0 |
| `Or` | Disjunction and cases | [abc_power_count](AbcPowers.lean#L16) | [abc_prime_equal](AbcRadical.lean#L30) | 8 |
| `Or.casesOn` | Disjunction and cases | [abc_power_count](AbcPowers.lean#L16) | [abc_indicator_exists](AbcRadical.lean#L36) | 6 |
| `Or.elim` | Disjunction and cases | [abc_power_count](AbcPowers.lean#L16) | [abc_growth](AbcGrowth.lean#L19) | 9 |
| `Or.imp` | Disjunction and cases | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `Or.imp_left` | Disjunction and cases | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Or.imp_right` | Disjunction and cases | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Or.inl` | Disjunction and cases | [abc_power_count](AbcPowers.lean#L16) | [abc_indicator_exists](AbcRadical.lean#L36) | 8 |
| `Or.inr` | Disjunction and cases | [abc_power_count](AbcPowers.lean#L16) | [abc_indicator_exists](AbcRadical.lean#L36) | 8 |
| `Or.rec` | Disjunction and cases | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 6 |
| `Or.resolve_left` | Disjunction and cases | [abc_power_count](AbcPowers.lean#L16) | [abc_power_step](AbcPowers.lean#L65) | 13 |
| `Or.resolve_right` | Disjunction and cases | [abc_power_count](AbcPowers.lean#L16) | [abc_repeat](AbcRepeat.lean#L18) | 9 |
| `Or.symm` | Disjunction and cases | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `PUnit` | Unit type | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `PUnit.unit` | Unit type | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Prod` | Pair | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Prod.fst` | Pair | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Prod.mk` | Pair | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Prod.snd` | Pair | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Trans` | Transitivity | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Trans.mk` | Transitivity | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Trans.trans` | Transitivity | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `True` | Truth | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `True.intro` | Truth | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Unit` | Unit type | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `Unit.unit` | Unit type | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `_private.Init.Core.0.Exists.elim.match_1_1` | Elaborated logical case split | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `_private.Init.Prelude.0.Or.elim.match_1_1` | Elaborated logical case split | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 9 |
| `_private.Init.PropLemmas.0.Exists.imp.match_1_1` | Elaborated logical case split | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 9 |
| `absurd` | Contradiction | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 9 |
| `and_congr` | Logical congruence | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `exists_congr` | Logical congruence | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `forall_congr'` | Logical congruence | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `id` | Identity | [abc_power_count](AbcPowers.lean#L16) | [abc_column_motion](AbcColumnMotion.lean#L24) | 9 |
| `imp_congr` | Logical congruence | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `imp_congr_ctx` | Logical congruence | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `imp_congr_left` | Logical congruence | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `imp_congr_right` | Logical congruence | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `instTransIff` | Equivalence transitivity | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `mt` | Contraposition | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `not_congr` | Logical congruence | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `or_congr` | Logical congruence | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 2 |
| `outParam` | Output parameter | [abc_return](AbcReturn.lean#L33) | Upstream only | 5 |
| `rfl` | Reflexivity | [abc_power_count](AbcPowers.lean#L16) | Upstream only | 6 |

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
| [AbcPowers](AbcPowers.lean) | [CountReturn](../number-theory/CountReturn.lean) |
| [AbcRadical](AbcRadical.lean) | [CountReturn](../number-theory/CountReturn.lean) |
| [AbcCap](AbcCap.lean) | [AbcPowers](AbcPowers.lean), [AbcRadical](AbcRadical.lean) |
| [AbcWitness](AbcWitness.lean) | [AbcCap](AbcCap.lean) |
| [AbcExtract](AbcExtract.lean) | [AbcWitness](AbcWitness.lean) |
| [AbcPoint](AbcPoint.lean) | [AbcCap](AbcCap.lean) |
| [AbcTail](AbcTail.lean) | [AbcPoint](AbcPoint.lean) |
| [AbcRepeat](AbcRepeat.lean) | [AbcTail](AbcTail.lean) |
| [AbcHeight](AbcHeight.lean) | [CountReturn](../number-theory/CountReturn.lean) |
| [AbcSupport](AbcSupport.lean) | [CountReturn](../number-theory/CountReturn.lean) |
| [AbcExcess](AbcExcess.lean) | [AbcTail](AbcTail.lean), [AbcHeight](AbcHeight.lean), [AbcWitness](AbcWitness.lean), [AbcSupport](AbcSupport.lean) |
| [AbcGrowth](AbcGrowth.lean) | [CountReturn](../number-theory/CountReturn.lean) |
| [AbcLinear](AbcLinear.lean) | [AbcTail](AbcTail.lean), [AbcSupport](AbcSupport.lean), [AbcGrowth](AbcGrowth.lean) |
| [AbcLaws](AbcLaws.lean) | [AbcRepeat](AbcRepeat.lean), [AbcExcess](AbcExcess.lean), [AbcLinear](AbcLinear.lean) |
| [AbcBlockOrder](AbcBlockOrder.lean) | [AbcLaws](AbcLaws.lean) |
| [AbcPack](AbcPack.lean) | [AbcExtract](AbcExtract.lean), [AbcBlockOrder](AbcBlockOrder.lean) |
| [AbcSplitRadical](AbcSplitRadical.lean) | [AbcLaws](AbcLaws.lean) |
| [AbcGap](AbcGap.lean) | [AbcPack](AbcPack.lean), [AbcSplitRadical](AbcSplitRadical.lean) |
| [AbcGapProbe](AbcGapProbe.lean) | [AbcGap](AbcGap.lean) |
| [AbcGapImage](AbcGapImage.lean) | [AbcGapProbe](AbcGapProbe.lean) |
| [AbcResidual](AbcResidual.lean) | [AbcPack](AbcPack.lean) |
| [AbcAccept](AbcAccept.lean) | [AbcGapImage](AbcGapImage.lean), [AbcResidual](AbcResidual.lean) |
| [AbcGroups](AbcGroups.lean) | [AbcPack](AbcPack.lean) |
| [AbcGrouped](AbcGrouped.lean) | [AbcGroups](AbcGroups.lean), [AbcSplitRadical](AbcSplitRadical.lean) |
| [AbcGroupBound](AbcGroupBound.lean) | [AbcGrouped](AbcGrouped.lean) |
| [AbcGroupHeight](AbcGroupHeight.lean) | [AbcGroupBound](AbcGroupBound.lean) |
| [AbcFinite](AbcFinite.lean) | [AbcGroupHeight](AbcGroupHeight.lean) |
| [AbcDigits](AbcDigits.lean) | [AbcGroupHeight](AbcGroupHeight.lean) |
| [AbcFourth](AbcFourth.lean) | [AbcGroupBound](AbcGroupBound.lean) |
| [AbcLayout](AbcLayout.lean) | [AbcDigits](AbcDigits.lean), [AbcFourth](AbcFourth.lean) |
| [AbcSlots](AbcSlots.lean) | [AbcGroupHeight](AbcGroupHeight.lean) |
| [AbcIndices](AbcIndices.lean) | [AbcGroupHeight](AbcGroupHeight.lean) |
| [AbcDigitLaw](AbcDigitLaw.lean) | [AbcIndices](AbcIndices.lean), [AbcDigits](AbcDigits.lean) |
| [AbcSlot](AbcSlot.lean) | [AbcDigitLaw](AbcDigitLaw.lean) |
| [AbcEncoded](AbcEncoded.lean) | [AbcLayout](AbcLayout.lean), [AbcSlots](AbcSlots.lean), [AbcSlot](AbcSlot.lean) |
| [AbcRadix](AbcRadix.lean) | [AbcGroupHeight](AbcGroupHeight.lean) |
| [AbcColumns](AbcColumns.lean) | [AbcLayout](AbcLayout.lean), [AbcIndices](AbcIndices.lean), [AbcRadix](AbcRadix.lean) |
| [AbcPattern](AbcPattern.lean) | [AbcEncoded](AbcEncoded.lean), [AbcColumns](AbcColumns.lean) |
| [AbcSaving](AbcSaving.lean) | [AbcColumns](AbcColumns.lean) |
| [AbcBudget](AbcBudget.lean) | [AbcGroupHeight](AbcGroupHeight.lean) |
| [AbcReduction](AbcReduction.lean) | [AbcFourth](AbcFourth.lean) |
| [AbcCompress](AbcCompress.lean) | [AbcSaving](AbcSaving.lean), [AbcBudget](AbcBudget.lean), [AbcReduction](AbcReduction.lean) |
| [AbcDigitLaws](AbcDigitLaws.lean) | [AbcCompress](AbcCompress.lean), [AbcDigitLaw](AbcDigitLaw.lean) |
| [AbcPatternBound](AbcPatternBound.lean) | [AbcFinite](AbcFinite.lean), [AbcPattern](AbcPattern.lean), [AbcDigitLaws](AbcDigitLaws.lean) |
| [AbcPositions](AbcPositions.lean) | [AbcEncoded](AbcEncoded.lean) |
| [AbcTop](AbcTop.lean) | [AbcLayout](AbcLayout.lean), [AbcIndices](AbcIndices.lean) |
| [AbcBalance](AbcBalance.lean) | [AbcPatternBound](AbcPatternBound.lean), [AbcPositions](AbcPositions.lean), [AbcTop](AbcTop.lean) |
| [AbcPatternLaws](AbcPatternLaws.lean) | [AbcBalance](AbcBalance.lean) |
| [AbcVolume](AbcVolume.lean) | [AbcPatternLaws](AbcPatternLaws.lean) |
| [AbcSpan](AbcSpan.lean) | [AbcVolume](AbcVolume.lean) |
| [AbcSavingWidth](AbcSavingWidth.lean) | [AbcSpan](AbcSpan.lean) |
| [AbcWord](AbcWord.lean) | [AbcPatternLaws](AbcPatternLaws.lean) |
| [AbcLabel](AbcLabel.lean) | [AbcWord](AbcWord.lean) |
| [AbcPigeon](AbcPigeon.lean) | [AbcPatternLaws](AbcPatternLaws.lean) |
| [AbcCensus](AbcCensus.lean) | [AbcLabel](AbcLabel.lean), [AbcPigeon](AbcPigeon.lean) |
| [AbcWidthPair](AbcWidthPair.lean) | [AbcPatternLaws](AbcPatternLaws.lean) |
| [AbcWordLength](AbcWordLength.lean) | [AbcWord](AbcWord.lean) |
| [AbcWordPair](AbcWordPair.lean) | [AbcWordLength](AbcWordLength.lean) |
| [AbcLabelBound](AbcLabelBound.lean) | [AbcLabel](AbcLabel.lean), [AbcSpan](AbcSpan.lean), [AbcWidthPair](AbcWidthPair.lean), [AbcWordPair](AbcWordPair.lean) |
| [AbcWidthCutoff](AbcWidthCutoff.lean) | [AbcPatternLaws](AbcPatternLaws.lean) |
| [AbcCoverage](AbcCoverage.lean) | [AbcCensus](AbcCensus.lean), [AbcLabelBound](AbcLabelBound.lean), [AbcWidthCutoff](AbcWidthCutoff.lean) |
| [AbcCeilingPower](AbcCeilingPower.lean) | [AbcPatternLaws](AbcPatternLaws.lean) |
| [AbcSparse](AbcSparse.lean) | [AbcCoverage](AbcCoverage.lean), [AbcCeilingPower](AbcCeilingPower.lean) |
| [AbcSurvey](AbcSurvey.lean) | [AbcCoverage](AbcCoverage.lean) |
| [AbcCensusLaws](AbcCensusLaws.lean) | [AbcSavingWidth](AbcSavingWidth.lean), [AbcSparse](AbcSparse.lean), [AbcSurvey](AbcSurvey.lean) |
| [AbcLabelCopies](AbcLabelCopies.lean) | [AbcCensusLaws](AbcCensusLaws.lean) |
| [AbcSpareWidth](AbcSpareWidth.lean) | [AbcCensusLaws](AbcCensusLaws.lean) |
| [AbcMass](AbcMass.lean) | [AbcCensusLaws](AbcCensusLaws.lean) |
| [AbcEventual](AbcEventual.lean) | [AbcPack](AbcPack.lean) |
| [AbcReaches](AbcReaches.lean) | [AbcAccept](AbcAccept.lean), [AbcEventual](AbcEventual.lean) |
| [AbcMotion](AbcMotion.lean) | [AbcReaches](AbcReaches.lean) |
| [AbcGapSize](AbcGapSize.lean) | [AbcPack](AbcPack.lean) |
| [AbcCutoff](AbcCutoff.lean) | [AbcMotion](AbcMotion.lean), [AbcGapSize](AbcGapSize.lean), [AbcFourth](AbcFourth.lean) |
| [AbcSecond](AbcSecond.lean) | [AbcCutoff](AbcCutoff.lean) |
| [AbcPairCube](AbcPairCube.lean) | [AbcPack](AbcPack.lean), [AbcSplitRadical](AbcSplitRadical.lean) |
| [AbcLarger](AbcLarger.lean) | [AbcSecond](AbcSecond.lean), [AbcPairCube](AbcPairCube.lean) |
| [AbcPairUniform](AbcPairUniform.lean) | [AbcLarger](AbcLarger.lean) |
| [AbcSquarePower](AbcSquarePower.lean) | [AbcFourth](AbcFourth.lean) |
| [AbcFurther](AbcFurther.lean) | [AbcPairUniform](AbcPairUniform.lean), [AbcSquarePower](AbcSquarePower.lean) |
| [AbcOutside](AbcOutside.lean) | [AbcFurther](AbcFurther.lean) |
| [AbcPairResidual](AbcPairResidual.lean) | [AbcFurther](AbcFurther.lean) |
| [AbcSecondLaws](AbcSecondLaws.lean) | [AbcOutside](AbcOutside.lean), [AbcPairResidual](AbcPairResidual.lean) |
| [AbcOddLeg](AbcOddLeg.lean) | [AbcSecondLaws](AbcSecondLaws.lean) |
| [AbcLegs](AbcLegs.lean) | [AbcOddLeg](AbcOddLeg.lean) |
| [AbcSquareJoin](AbcSquareJoin.lean) | [AbcTail](AbcTail.lean) |
| [AbcTurnSquare](AbcTurnSquare.lean) | [AbcSquareJoin](AbcSquareJoin.lean) |
| [AbcTurnMeasure](AbcTurnMeasure.lean) | [AbcLegs](AbcLegs.lean), [AbcTurnSquare](AbcTurnSquare.lean) |
| [AbcLegSupport](AbcLegSupport.lean) | [AbcSecondLaws](AbcSecondLaws.lean) |
| [AbcLegProduct](AbcLegProduct.lean) | [AbcLegSupport](AbcLegSupport.lean) |
| [AbcRightLift](AbcRightLift.lean) | [AbcLegs](AbcLegs.lean), [AbcTurnSquare](AbcTurnSquare.lean), [AbcLegProduct](AbcLegProduct.lean) |
| [AbcNormFresh](AbcNormFresh.lean) | [AbcRightLift](AbcRightLift.lean) |
| [AbcTwoHits](AbcTwoHits.lean) | [AbcRightLift](AbcRightLift.lean) |
| [AbcFreshLeg](AbcFreshLeg.lean) | [AbcRightLift](AbcRightLift.lean) |
| [AbcNewFactors](AbcNewFactors.lean) | [AbcNormFresh](AbcNormFresh.lean), [AbcTwoHits](AbcTwoHits.lean), [AbcFreshLeg](AbcFreshLeg.lean), [AbcTurnMeasure](AbcTurnMeasure.lean) |
| [AbcSquareDescent](AbcSquareDescent.lean) | [AbcFourth](AbcFourth.lean) |
| [AbcLegHeight](AbcLegHeight.lean) | [AbcNewFactors](AbcNewFactors.lean), [AbcSquareDescent](AbcSquareDescent.lean) |
| [AbcTurnBound](AbcTurnBound.lean) | [AbcTurnMeasure](AbcTurnMeasure.lean), [AbcLegHeight](AbcLegHeight.lean) |
| [AbcTurnUniform](AbcTurnUniform.lean) | [AbcTurnBound](AbcTurnBound.lean) |
| [AbcRightLaws](AbcRightLaws.lean) | [AbcTurnUniform](AbcTurnUniform.lean) |
| [AbcFaceDivisor](AbcFaceDivisor.lean) | [AbcRightLaws](AbcRightLaws.lean) |
| [AbcFaceGrowth](AbcFaceGrowth.lean) | [AbcFaceDivisor](AbcFaceDivisor.lean) |
| [AbcFacePower](AbcFacePower.lean) | [AbcRightLaws](AbcRightLaws.lean) |
| [AbcFaceOutside](AbcFaceOutside.lean) | [AbcFaceGrowth](AbcFaceGrowth.lean), [AbcFacePower](AbcFacePower.lean) |
| [AbcSingleStrip](AbcSingleStrip.lean) | [AbcFaceOutside](AbcFaceOutside.lean) |
| [AbcSmallPrime](AbcSmallPrime.lean) | [AbcFaceOutside](AbcFaceOutside.lean) |
| [AbcCharge](AbcCharge.lean) | [AbcSingleStrip](AbcSingleStrip.lean), [AbcSmallPrime](AbcSmallPrime.lean) |
| [AbcPerPrime](AbcPerPrime.lean) | [AbcCharge](AbcCharge.lean) |
| [AbcLight](AbcLight.lean) | [AbcLabelCopies](AbcLabelCopies.lean), [AbcSpareWidth](AbcSpareWidth.lean), [AbcMass](AbcMass.lean), [AbcPerPrime](AbcPerPrime.lean) |
| [AbcMassLift](AbcMassLift.lean) | [AbcMass](AbcMass.lean) |
| [AbcHighLift](AbcHighLift.lean) | [AbcMassLift](AbcMassLift.lean) |
| [AbcMassPower](AbcMassPower.lean) | [AbcMass](AbcMass.lean) |
| [AbcHighException](AbcHighException.lean) | [AbcHighLift](AbcHighLift.lean), [AbcMassPower](AbcMassPower.lean) |
| [AbcMassLimits](AbcMassLimits.lean) | [AbcLight](AbcLight.lean), [AbcHighException](AbcHighException.lean) |
| [AbcMassGap](AbcMassGap.lean) | [AbcMass](AbcMass.lean), [AbcGapImage](AbcGapImage.lean) |
| [AbcOddStep](AbcOddStep.lean) | [AbcFaceOutside](AbcFaceOutside.lean) |
| [AbcOddStart](AbcOddStart.lean) | [AbcFaceOutside](AbcFaceOutside.lean) |
| [AbcLengthSupply](AbcLengthSupply.lean) | [AbcFaceOutside](AbcFaceOutside.lean) |
| [AbcOddLength](AbcOddLength.lean) | [AbcLengthSupply](AbcLengthSupply.lean) |
| [AbcOddChain](AbcOddChain.lean) | [AbcOddStep](AbcOddStep.lean), [AbcOddStart](AbcOddStart.lean), [AbcOddLength](AbcOddLength.lean) |
| [AbcLargeTerm](AbcLargeTerm.lean) | [AbcPerPrime](AbcPerPrime.lean) |
| [AbcOddPoint](AbcOddPoint.lean) | [AbcOddChain](AbcOddChain.lean), [AbcLargeTerm](AbcLargeTerm.lean) |
| [AbcSpend](AbcSpend.lean) | [AbcPerPrime](AbcPerPrime.lean) |
| [AbcOddTransfer](AbcOddTransfer.lean) | [AbcOddPoint](AbcOddPoint.lean), [AbcSpend](AbcSpend.lean) |
| [AbcOddReverse](AbcOddReverse.lean) | [AbcOddTransfer](AbcOddTransfer.lean) |
| [AbcChainLaws](AbcChainLaws.lean) | [AbcOddReverse](AbcOddReverse.lean) |
| [AbcFreshStep](AbcFreshStep.lean) | [AbcChainLaws](AbcChainLaws.lean) |
| [AbcStage](AbcStage.lean) | [AbcFreshStep](AbcFreshStep.lean) |
| [AbcFreshGrowth](AbcFreshGrowth.lean) | [AbcChainLaws](AbcChainLaws.lean) |
| [AbcResidueAction](AbcResidueAction.lean) | [AbcChainLaws](AbcChainLaws.lean) |
| [AbcRowProduct](AbcRowProduct.lean) | [AbcChainLaws](AbcChainLaws.lean) |
| [AbcBandProduct](AbcBandProduct.lean) | [AbcResidueAction](AbcResidueAction.lean), [AbcRowProduct](AbcRowProduct.lean) |
| [AbcPrimeReturn](AbcPrimeReturn.lean) | [AbcBandProduct](AbcBandProduct.lean) |
| [AbcNegativeOrder](AbcNegativeOrder.lean) | [AbcChainLaws](AbcChainLaws.lean) |
| [AbcFreshPrime](AbcFreshPrime.lean) | [AbcPrimeReturn](AbcPrimeReturn.lean), [AbcFreshStep](AbcFreshStep.lean), [AbcNegativeOrder](AbcNegativeOrder.lean) |
| [AbcStageGrowth](AbcStageGrowth.lean) | [AbcStage](AbcStage.lean), [AbcFreshGrowth](AbcFreshGrowth.lean), [AbcFreshPrime](AbcFreshPrime.lean) |
| [AbcEstimateProduct](AbcEstimateProduct.lean) | [AbcChainLaws](AbcChainLaws.lean) |
| [AbcFreshBound](AbcFreshBound.lean) | [AbcStage](AbcStage.lean), [AbcEstimateProduct](AbcEstimateProduct.lean) |
| [AbcFreshDescent](AbcFreshDescent.lean) | [AbcEstimateProduct](AbcEstimateProduct.lean) |
| [AbcFreshReverse](AbcFreshReverse.lean) | [AbcFreshBound](AbcFreshBound.lean), [AbcFreshDescent](AbcFreshDescent.lean) |
| [AbcFreshLaws](AbcFreshLaws.lean) | [AbcStageGrowth](AbcStageGrowth.lean), [AbcFreshReverse](AbcFreshReverse.lean) |
| [AbcMovingIndex](AbcMovingIndex.lean) | [AbcHighLift](AbcHighLift.lean), [AbcFreshLaws](AbcFreshLaws.lean) |
| [AbcMassLaws](AbcMassLaws.lean) | [AbcMassLimits](AbcMassLimits.lean), [AbcMassGap](AbcMassGap.lean), [AbcMovingIndex](AbcMovingIndex.lean) |
| [AbcBucketRadical](AbcBucketRadical.lean) | [AbcMassLaws](AbcMassLaws.lean) |
| [AbcBucketWidth](AbcBucketWidth.lean) | [AbcMassLaws](AbcMassLaws.lean) |
| [AbcCeilingMass](AbcCeilingMass.lean) | [AbcMassLaws](AbcMassLaws.lean) |
| [AbcBucketEntry](AbcBucketEntry.lean) | [AbcBucketRadical](AbcBucketRadical.lean), [AbcBucketWidth](AbcBucketWidth.lean), [AbcCeilingMass](AbcCeilingMass.lean) |
| [AbcBucketCode](AbcBucketCode.lean) | [AbcMassLaws](AbcMassLaws.lean) |
| [AbcBucketIndices](AbcBucketIndices.lean) | [AbcMassLaws](AbcMassLaws.lean) |
| [AbcBucketLength](AbcBucketLength.lean) | [AbcBucketWidth](AbcBucketWidth.lean), [AbcCeilingMass](AbcCeilingMass.lean) |
| [AbcBucketSparse](AbcBucketSparse.lean) | [AbcBucketEntry](AbcBucketEntry.lean), [AbcBucketCode](AbcBucketCode.lean), [AbcBucketIndices](AbcBucketIndices.lean), [AbcBucketLength](AbcBucketLength.lean) |
| [AbcCeilingTransfer](AbcCeilingTransfer.lean) | [AbcCeilingMass](AbcCeilingMass.lean) |
| [AbcEnlarge](AbcEnlarge.lean) | [AbcMassLaws](AbcMassLaws.lean) |
| [AbcAllCeiling](AbcAllCeiling.lean) | [AbcBucketSparse](AbcBucketSparse.lean), [AbcCeilingTransfer](AbcCeilingTransfer.lean), [AbcEnlarge](AbcEnlarge.lean) |
| [AbcTightRadical](AbcTightRadical.lean) | [AbcMassLaws](AbcMassLaws.lean) |
| [AbcRadicalSplit](AbcRadicalSplit.lean) | [AbcBucketIndices](AbcBucketIndices.lean), [AbcTightRadical](AbcTightRadical.lean) |
| [AbcVaryingCut](AbcVaryingCut.lean) | [AbcMassLaws](AbcMassLaws.lean) |
| [AbcBucketLaws](AbcBucketLaws.lean) | [AbcBucketSparse](AbcBucketSparse.lean), [AbcRadicalSplit](AbcRadicalSplit.lean), [AbcVaryingCut](AbcVaryingCut.lean) |
| [AbcFullCount](AbcFullCount.lean) | [AbcAllCeiling](AbcAllCeiling.lean) |
| [AbcFixedDegree](AbcFixedDegree.lean) | [AbcMassLaws](AbcMassLaws.lean) |
| [AbcDegreeRatio](AbcDegreeRatio.lean) | [AbcFixedDegree](AbcFixedDegree.lean) |
| [AbcCeilingObstruction](AbcCeilingObstruction.lean) | [AbcCeilingMass](AbcCeilingMass.lean) |
| [AbcCapacity](AbcCapacity.lean) | [AbcCeilingMass](AbcCeilingMass.lean) |
| [AbcCapacityLaws](AbcCapacityLaws.lean) | [AbcCapacity](AbcCapacity.lean) |
| [AbcMomentLaws](AbcMomentLaws.lean) | [AbcBucketLaws](AbcBucketLaws.lean), [AbcFullCount](AbcFullCount.lean), [AbcDegreeRatio](AbcDegreeRatio.lean), [AbcCeilingObstruction](AbcCeilingObstruction.lean), [AbcCapacityLaws](AbcCapacityLaws.lean) |
| [AbcSlopeDivisor](AbcSlopeDivisor.lean) | [AbcMomentLaws](AbcMomentLaws.lean) |
| [AbcSlopeEqual](AbcSlopeEqual.lean) | [AbcMomentLaws](AbcMomentLaws.lean) |
| [AbcSlopeCross](AbcSlopeCross.lean) | [AbcSlopeDivisor](AbcSlopeDivisor.lean), [AbcSlopeEqual](AbcSlopeEqual.lean) |
| [AbcSlopeDigits](AbcSlopeDigits.lean) | [AbcMomentLaws](AbcMomentLaws.lean) |
| [AbcSlopeSlot](AbcSlopeSlot.lean) | [AbcMomentLaws](AbcMomentLaws.lean) |
| [AbcSlopeNarrow](AbcSlopeNarrow.lean) | [AbcSlopeSlot](AbcSlopeSlot.lean) |
| [AbcSlopeBox](AbcSlopeBox.lean) | [AbcSlopeNarrow](AbcSlopeNarrow.lean), [AbcSlopeEqual](AbcSlopeEqual.lean), [AbcSlopeDivisor](AbcSlopeDivisor.lean) |
| [AbcSlopeList](AbcSlopeList.lean) | [AbcSlopeBox](AbcSlopeBox.lean) |
| [AbcSlopeQuotient](AbcSlopeQuotient.lean) | [AbcMomentLaws](AbcMomentLaws.lean) |
| [AbcSlopeBand](AbcSlopeBand.lean) | [AbcSlopeCross](AbcSlopeCross.lean), [AbcSlopeDigits](AbcSlopeDigits.lean), [AbcSlopeList](AbcSlopeList.lean), [AbcSlopeQuotient](AbcSlopeQuotient.lean) |
| [AbcSlopeRepeats](AbcSlopeRepeats.lean) | [AbcMomentLaws](AbcMomentLaws.lean) |
| [AbcSlopeThreshold](AbcSlopeThreshold.lean) | [AbcSlopeRepeats](AbcSlopeRepeats.lean) |
| [AbcSlopeLoss](AbcSlopeLoss.lean) | [AbcMomentLaws](AbcMomentLaws.lean) |
| [AbcSlopePosition](AbcSlopePosition.lean) | [AbcMomentLaws](AbcMomentLaws.lean) |
| [AbcSlopeKey](AbcSlopeKey.lean) | [AbcSlopeLoss](AbcSlopeLoss.lean), [AbcSlopePosition](AbcSlopePosition.lean), [AbcSlopeRepeats](AbcSlopeRepeats.lean) |
| [AbcSlopePowerCross](AbcSlopePowerCross.lean) | [AbcSlopeDigits](AbcSlopeDigits.lean) |
| [AbcSlopeExceptions](AbcSlopeExceptions.lean) | [AbcSlopeKey](AbcSlopeKey.lean), [AbcSlopeList](AbcSlopeList.lean), [AbcSlopeCross](AbcSlopeCross.lean), [AbcSlopePowerCross](AbcSlopePowerCross.lean) |
| [AbcSlopeActual](AbcSlopeActual.lean) | [AbcSlopeBand](AbcSlopeBand.lean), [AbcSlopeThreshold](AbcSlopeThreshold.lean), [AbcSlopeExceptions](AbcSlopeExceptions.lean) |
| [AbcSlopeLaws](AbcSlopeLaws.lean) | [AbcSlopeActual](AbcSlopeActual.lean) |
| [AbcOutputEntry](AbcOutputEntry.lean) | [AbcSlopeLaws](AbcSlopeLaws.lean) |
| [AbcOutputCost](AbcOutputCost.lean) | [AbcSlopeLaws](AbcSlopeLaws.lean) |
| [AbcOutputBudget](AbcOutputBudget.lean) | [AbcSlopeLaws](AbcSlopeLaws.lean) |
| [AbcOutputColumns](AbcOutputColumns.lean) | [AbcOutputEntry](AbcOutputEntry.lean), [AbcOutputCost](AbcOutputCost.lean), [AbcOutputBudget](AbcOutputBudget.lean) |
| [AbcOutputWord](AbcOutputWord.lean) | [AbcSlopeLaws](AbcSlopeLaws.lean) |
| [AbcOutputLayout](AbcOutputLayout.lean) | [AbcOutputWord](AbcOutputWord.lean) |
| [AbcOutputWidths](AbcOutputWidths.lean) | [AbcSlopeLaws](AbcSlopeLaws.lean) |
| [AbcOutputEncode](AbcOutputEncode.lean) | [AbcOutputColumns](AbcOutputColumns.lean), [AbcOutputLayout](AbcOutputLayout.lean), [AbcOutputWidths](AbcOutputWidths.lean) |
| [AbcOutputCeiling](AbcOutputCeiling.lean) | [AbcSlopeLaws](AbcSlopeLaws.lean) |
| [AbcOutputCount](AbcOutputCount.lean) | [AbcOutputEncode](AbcOutputEncode.lean), [AbcOutputCeiling](AbcOutputCeiling.lean) |
| [AbcOutputSlice](AbcOutputSlice.lean) | [AbcOutputEntry](AbcOutputEntry.lean) |
| [AbcOutputSparse](AbcOutputSparse.lean) | [AbcOutputCount](AbcOutputCount.lean), [AbcOutputSlice](AbcOutputSlice.lean) |
| [AbcOutputHeight](AbcOutputHeight.lean) | [AbcOutputEntry](AbcOutputEntry.lean) |
| [AbcOutputEmpty](AbcOutputEmpty.lean) | [AbcOutputHeight](AbcOutputHeight.lean), [AbcOutputSlice](AbcOutputSlice.lean) |
| [AbcOutputLift](AbcOutputLift.lean) | [AbcOutputEntry](AbcOutputEntry.lean) |
| [AbcOutputRoot](AbcOutputRoot.lean) | [AbcOutputEmpty](AbcOutputEmpty.lean), [AbcOutputLift](AbcOutputLift.lean) |
| [AbcOutputLaws](AbcOutputLaws.lean) | [AbcOutputSparse](AbcOutputSparse.lean), [AbcOutputRoot](AbcOutputRoot.lean) |
| [AbcSliceFactor](AbcSliceFactor.lean) | [AbcOutputLaws](AbcOutputLaws.lean) |
| [AbcSliceParts](AbcSliceParts.lean) | [AbcSliceFactor](AbcSliceFactor.lean) |
| [AbcSliceTag](AbcSliceTag.lean) | [AbcOutputLaws](AbcOutputLaws.lean) |
| [AbcSliceDecode](AbcSliceDecode.lean) | [AbcSliceTag](AbcSliceTag.lean) |
| [AbcSliceChoice](AbcSliceChoice.lean) | [AbcSliceDecode](AbcSliceDecode.lean) |
| [AbcSliceMin](AbcSliceMin.lean) | [AbcOutputLaws](AbcOutputLaws.lean) |
| [AbcSlicePower](AbcSlicePower.lean) | [AbcOutputLaws](AbcOutputLaws.lean) |
| [AbcSliceSelect](AbcSliceSelect.lean) | [AbcSliceChoice](AbcSliceChoice.lean), [AbcSliceMin](AbcSliceMin.lean), [AbcSliceFactor](AbcSliceFactor.lean), [AbcSlicePower](AbcSlicePower.lean) |
| [AbcSliceLight](AbcSliceLight.lean) | [AbcSliceSelect](AbcSliceSelect.lean) |
| [AbcSliceBounds](AbcSliceBounds.lean) | [AbcSliceLight](AbcSliceLight.lean) |
| [AbcSliceColumns](AbcSliceColumns.lean) | [AbcOutputLaws](AbcOutputLaws.lean) |
| [AbcSlicePack](AbcSlicePack.lean) | [AbcSliceSelect](AbcSliceSelect.lean), [AbcSliceColumns](AbcSliceColumns.lean) |
| [AbcSliceEncode](AbcSliceEncode.lean) | [AbcSlicePack](AbcSlicePack.lean) |
| [AbcSliceCount](AbcSliceCount.lean) | [AbcSliceEncode](AbcSliceEncode.lean) |
| [AbcSliceScales](AbcSliceScales.lean) | [AbcSliceCount](AbcSliceCount.lean) |
| [AbcSliceTake](AbcSliceTake.lean) | [AbcOutputLaws](AbcOutputLaws.lean) |
| [AbcSliceSavings](AbcSliceSavings.lean) | [AbcSliceBounds](AbcSliceBounds.lean), [AbcSliceScales](AbcSliceScales.lean), [AbcSliceTake](AbcSliceTake.lean) |
| [AbcSliceReserve](AbcSliceReserve.lean) | [AbcOutputLaws](AbcOutputLaws.lean) |
| [AbcSliceWide](AbcSliceWide.lean) | [AbcSliceReserve](AbcSliceReserve.lean), [AbcSliceFactor](AbcSliceFactor.lean) |
| [AbcSliceWideCode](AbcSliceWideCode.lean) | [AbcSliceWide](AbcSliceWide.lean) |
| [AbcSliceIndices](AbcSliceIndices.lean) | [AbcOutputLaws](AbcOutputLaws.lean) |
| [AbcSliceWideCount](AbcSliceWideCount.lean) | [AbcSliceWideCode](AbcSliceWideCode.lean), [AbcSliceIndices](AbcSliceIndices.lean), [AbcSliceTake](AbcSliceTake.lean) |
| [AbcSliceFirst](AbcSliceFirst.lean) | [AbcSliceSavings](AbcSliceSavings.lean), [AbcSliceWideCount](AbcSliceWideCount.lean) |
| [AbcSliceLaws](AbcSliceLaws.lean) | [AbcSliceParts](AbcSliceParts.lean), [AbcSliceFirst](AbcSliceFirst.lean) |
| [AbcSpanIndex](AbcSpanIndex.lean) | [AbcSliceLaws](AbcSliceLaws.lean) |
| [AbcSpanGap](AbcSpanGap.lean) | [AbcSliceLaws](AbcSliceLaws.lean) |
| [AbcSpanPower](AbcSpanPower.lean) | [AbcSliceLaws](AbcSliceLaws.lean) |
| [AbcSpanBound](AbcSpanBound.lean) | [AbcSpanGap](AbcSpanGap.lean), [AbcSpanPower](AbcSpanPower.lean) |
| [AbcSpanBernoulli](AbcSpanBernoulli.lean) | [AbcSliceLaws](AbcSliceLaws.lean) |
| [AbcSpanSource](AbcSpanSource.lean) | [AbcSpanBound](AbcSpanBound.lean), [AbcSpanBernoulli](AbcSpanBernoulli.lean) |
| [AbcSpanScale](AbcSpanScale.lean) | [AbcSpanBound](AbcSpanBound.lean) |
| [AbcSpanRoom](AbcSpanRoom.lean) | [AbcSpanScale](AbcSpanScale.lean) |
| [AbcSpanReady](AbcSpanReady.lean) | [AbcSpanSource](AbcSpanSource.lean), [AbcSpanRoom](AbcSpanRoom.lean) |
| [AbcSpanUniform](AbcSpanUniform.lean) | [AbcSpanIndex](AbcSpanIndex.lean), [AbcSpanReady](AbcSpanReady.lean) |
| [AbcSpacingLaws](AbcSpacingLaws.lean) | [AbcSpanUniform](AbcSpanUniform.lean) |
| [AbcOccurrenceCost](AbcOccurrenceCost.lean) | [AbcSpacingLaws](AbcSpacingLaws.lean) |
| [AbcOccurrenceStrip](AbcOccurrenceStrip.lean) | [AbcSpacingLaws](AbcSpacingLaws.lean) |
| [AbcOccurrenceCover](AbcOccurrenceCover.lean) | [AbcOccurrenceStrip](AbcOccurrenceStrip.lean) |
| [AbcOccurrenceProduct](AbcOccurrenceProduct.lean) | [AbcOccurrenceCost](AbcOccurrenceCost.lean), [AbcOccurrenceCover](AbcOccurrenceCover.lean) |
| [AbcOccurrenceJoin](AbcOccurrenceJoin.lean) | [AbcSpacingLaws](AbcSpacingLaws.lean) |
| [AbcOccurrenceCollect](AbcOccurrenceCollect.lean) | [AbcOccurrenceJoin](AbcOccurrenceJoin.lean) |
| [AbcOccurrenceMotion](AbcOccurrenceMotion.lean) | [AbcSpacingLaws](AbcSpacingLaws.lean) |
| [AbcOccurrenceRealize](AbcOccurrenceRealize.lean) | [AbcOccurrenceCollect](AbcOccurrenceCollect.lean), [AbcOccurrenceMotion](AbcOccurrenceMotion.lean), [AbcOccurrenceCover](AbcOccurrenceCover.lean) |
| [AbcOccurrencePrincipal](AbcOccurrencePrincipal.lean) | [AbcOccurrenceMotion](AbcOccurrenceMotion.lean) |
| [AbcOccurrenceFactor](AbcOccurrenceFactor.lean) | [AbcOccurrencePrincipal](AbcOccurrencePrincipal.lean) |
| [AbcOccurrenceData](AbcOccurrenceData.lean) | [AbcOccurrenceProduct](AbcOccurrenceProduct.lean), [AbcOccurrenceRealize](AbcOccurrenceRealize.lean), [AbcOccurrenceFactor](AbcOccurrenceFactor.lean) |
| [AbcOccurrenceLift](AbcOccurrenceLift.lean) | [AbcSpacingLaws](AbcSpacingLaws.lean) |
| [AbcOccurrenceBound](AbcOccurrenceBound.lean) | [AbcOccurrenceData](AbcOccurrenceData.lean), [AbcOccurrenceLift](AbcOccurrenceLift.lean) |
| [AbcOccurrenceFourth](AbcOccurrenceFourth.lean) | [AbcSpacingLaws](AbcSpacingLaws.lean) |
| [AbcOccurrenceCombine](AbcOccurrenceCombine.lean) | [AbcSpacingLaws](AbcSpacingLaws.lean) |
| [AbcOccurrenceForward](AbcOccurrenceForward.lean) | [AbcOccurrenceBound](AbcOccurrenceBound.lean), [AbcOccurrenceFourth](AbcOccurrenceFourth.lean), [AbcOccurrenceCombine](AbcOccurrenceCombine.lean) |
| [AbcOccurrencePrime](AbcOccurrencePrime.lean) | [AbcOccurrenceFactor](AbcOccurrenceFactor.lean) |
| [AbcOccurrencePower](AbcOccurrencePower.lean) | [AbcOccurrencePrime](AbcOccurrencePrime.lean) |
| [AbcOccurrenceExact](AbcOccurrenceExact.lean) | [AbcOccurrenceData](AbcOccurrenceData.lean), [AbcOccurrencePower](AbcOccurrencePower.lean), [AbcOccurrencePrime](AbcOccurrencePrime.lean) |
| [AbcOccurrenceCommon](AbcOccurrenceCommon.lean) | [AbcOccurrenceFactor](AbcOccurrenceFactor.lean), [AbcOccurrencePrime](AbcOccurrencePrime.lean) |
| [AbcOccurrenceValuation](AbcOccurrenceValuation.lean) | [AbcOccurrencePower](AbcOccurrencePower.lean) |
| [AbcOccurrenceReduce](AbcOccurrenceReduce.lean) | [AbcOccurrenceCover](AbcOccurrenceCover.lean) |
| [AbcOccurrenceSharp](AbcOccurrenceSharp.lean) | [AbcOccurrenceReduce](AbcOccurrenceReduce.lean), [AbcOccurrenceData](AbcOccurrenceData.lean), [AbcOccurrenceFourth](AbcOccurrenceFourth.lean) |
| [AbcOccurrenceLaws](AbcOccurrenceLaws.lean) | [AbcOccurrenceForward](AbcOccurrenceForward.lean), [AbcOccurrenceExact](AbcOccurrenceExact.lean), [AbcOccurrenceCommon](AbcOccurrenceCommon.lean), [AbcOccurrenceValuation](AbcOccurrenceValuation.lean), [AbcOccurrenceSharp](AbcOccurrenceSharp.lean) |
| [AbcOccurrenceMinimum](AbcOccurrenceMinimum.lean) | [AbcOccurrenceData](AbcOccurrenceData.lean) |
| [AbcOccurrenceWeight](AbcOccurrenceWeight.lean) | [AbcOccurrenceMinimum](AbcOccurrenceMinimum.lean), [AbcOccurrenceSharp](AbcOccurrenceSharp.lean) |
| [AbcOccurrenceTransfer](AbcOccurrenceTransfer.lean) | [AbcOccurrenceFourth](AbcOccurrenceFourth.lean) |
| [AbcOccurrenceRange](AbcOccurrenceRange.lean) | [AbcOccurrenceWeight](AbcOccurrenceWeight.lean), [AbcOccurrenceTransfer](AbcOccurrenceTransfer.lean) |
| [AbcSmooth](AbcSmooth.lean) | [AbcOccurrenceLaws](AbcOccurrenceLaws.lean), [AbcOccurrenceRange](AbcOccurrenceRange.lean) |
| [AbcSmoothPrimePower](AbcSmoothPrimePower.lean) | [AbcSmooth](AbcSmooth.lean) |
| [AbcSmoothTwo](AbcSmoothTwo.lean) | [AbcSmooth](AbcSmooth.lean) |
| [AbcSmoothOddStep](AbcSmoothOddStep.lean) | [AbcSmooth](AbcSmooth.lean) |
| [AbcSmoothOddEqual](AbcSmoothOddEqual.lean) | [AbcSmoothTwo](AbcSmoothTwo.lean), [AbcSmoothOddStep](AbcSmoothOddStep.lean) |
| [AbcSmoothStripBound](AbcSmoothStripBound.lean) | [AbcSmooth](AbcSmooth.lean) |
| [AbcSmoothEntry](AbcSmoothEntry.lean) | [AbcSmoothStripBound](AbcSmoothStripBound.lean) |
| [AbcSmoothSplit](AbcSmoothSplit.lean) | [AbcSmoothEntry](AbcSmoothEntry.lean), [AbcSmoothTwo](AbcSmoothTwo.lean) |
| [AbcSmoothSquare](AbcSmoothSquare.lean) | [AbcSmoothTwo](AbcSmoothTwo.lean) |
| [AbcSmoothNeighborBound](AbcSmoothNeighborBound.lean) | [AbcSmoothPrimePower](AbcSmoothPrimePower.lean), [AbcSmoothOddEqual](AbcSmoothOddEqual.lean), [AbcSmoothSplit](AbcSmoothSplit.lean), [AbcSmoothSquare](AbcSmoothSquare.lean) |
| [AbcSmoothNine](AbcSmoothNine.lean) | [AbcSmooth](AbcSmooth.lean) |
| [AbcSmoothFew](AbcSmoothFew.lean) | [AbcSmoothSplit](AbcSmoothSplit.lean) |
| [AbcSmoothException](AbcSmoothException.lean) | [AbcSmoothNeighborBound](AbcSmoothNeighborBound.lean), [AbcSmoothNine](AbcSmoothNine.lean), [AbcSmoothFew](AbcSmoothFew.lean) |
| [AbcSmoothExtract](AbcSmoothExtract.lean) | [AbcSmooth](AbcSmooth.lean) |
| [AbcSmoothDigits](AbcSmoothDigits.lean) | [AbcSmooth](AbcSmooth.lean) |
| [AbcSmoothPrice](AbcSmoothPrice.lean) | [AbcSmooth](AbcSmooth.lean) |
| [AbcSmoothWidth](AbcSmoothWidth.lean) | [AbcSmoothExtract](AbcSmoothExtract.lean), [AbcSmoothDigits](AbcSmoothDigits.lean), [AbcSmoothPrice](AbcSmoothPrice.lean) |
| [AbcSmoothFloor](AbcSmoothFloor.lean) | [AbcSmooth](AbcSmooth.lean) |
| [AbcSmoothList](AbcSmoothList.lean) | [AbcSmooth](AbcSmooth.lean) |
| [AbcSmoothPairs](AbcSmoothPairs.lean) | [AbcSmoothWidth](AbcSmoothWidth.lean), [AbcSmoothEntry](AbcSmoothEntry.lean), [AbcSmoothFloor](AbcSmoothFloor.lean), [AbcSmoothList](AbcSmoothList.lean) |
| [AbcSmoothCount](AbcSmoothCount.lean) | [AbcSmoothPairs](AbcSmoothPairs.lean) |
| [AbcSmoothLift](AbcSmoothLift.lean) | [AbcSmooth](AbcSmooth.lean) |
| [AbcSmoothTarget](AbcSmoothTarget.lean) | [AbcSmoothCount](AbcSmoothCount.lean), [AbcSmoothLift](AbcSmoothLift.lean) |
| [AbcSmoothLast](AbcSmoothLast.lean) | [AbcSmoothException](AbcSmoothException.lean), [AbcSmoothTarget](AbcSmoothTarget.lean) |
| [AbcSmoothLinear](AbcSmoothLinear.lean) | [AbcSmoothTarget](AbcSmoothTarget.lean) |
| [AbcSmoothBoth](AbcSmoothBoth.lean) | [AbcSmoothEntry](AbcSmoothEntry.lean) |
| [AbcSmoothStep](AbcSmoothStep.lean) | [AbcSmooth](AbcSmooth.lean) |
| [AbcSmoothFill](AbcSmoothFill.lean) | [AbcSmoothBoth](AbcSmoothBoth.lean), [AbcSmoothStep](AbcSmoothStep.lean), [AbcSmoothTarget](AbcSmoothTarget.lean) |
| [AbcSmoothRound](AbcSmoothRound.lean) | [AbcSmooth](AbcSmooth.lean) |
| [AbcSmoothReach](AbcSmoothReach.lean) | [AbcSmooth](AbcSmooth.lean) |
| [AbcSmoothBackward](AbcSmoothBackward.lean) | [AbcSmoothLinear](AbcSmoothLinear.lean), [AbcSmoothFill](AbcSmoothFill.lean), [AbcSmoothRound](AbcSmoothRound.lean), [AbcSmoothReach](AbcSmoothReach.lean) |
| [AbcSmoothBorder](AbcSmoothBorder.lean) | [AbcSmoothPairs](AbcSmoothPairs.lean) |
| [AbcSmoothLaws](AbcSmoothLaws.lean) | [AbcSmoothLast](AbcSmoothLast.lean), [AbcSmoothBackward](AbcSmoothBackward.lean), [AbcSmoothBorder](AbcSmoothBorder.lean) |
| [AbcParcelCross](AbcParcelCross.lean) | [AbcSmoothLaws](AbcSmoothLaws.lean) |
| [AbcParcelCover](AbcParcelCover.lean) | [AbcParcelCross](AbcParcelCross.lean) |
| [AbcParcelSplit](AbcParcelSplit.lean) | [AbcSmoothLaws](AbcSmoothLaws.lean) |
| [AbcParcelJoin](AbcParcelJoin.lean) | [AbcSmoothLaws](AbcSmoothLaws.lean) |
| [AbcParcelFork](AbcParcelFork.lean) | [AbcParcelCover](AbcParcelCover.lean), [AbcParcelSplit](AbcParcelSplit.lean), [AbcParcelJoin](AbcParcelJoin.lean) |
| [AbcParcelTree](AbcParcelTree.lean) | [AbcParcelFork](AbcParcelFork.lean) |
| [AbcParcelWindow](AbcParcelWindow.lean) | [AbcParcelTree](AbcParcelTree.lean) |
| [AbcParcelTable](AbcParcelTable.lean) | [AbcParcelWindow](AbcParcelWindow.lean) |
| [AbcParcelBand](AbcParcelBand.lean) | [AbcParcelTable](AbcParcelTable.lean) |
| [AbcParcelList](AbcParcelList.lean) | [AbcParcelBand](AbcParcelBand.lean) |
| [AbcParcelEntries](AbcParcelEntries.lean) | [AbcParcelList](AbcParcelList.lean) |
| [AbcParcelPrice](AbcParcelPrice.lean) | [AbcParcelEntries](AbcParcelEntries.lean) |
| [AbcParcelCut](AbcParcelCut.lean) | [AbcParcelPrice](AbcParcelPrice.lean) |
| [AbcParcelLimit](AbcParcelLimit.lean) | [AbcParcelCut](AbcParcelCut.lean) |
| [AbcParcelPass](AbcParcelPass.lean) | [AbcParcelEntries](AbcParcelEntries.lean) |
| [AbcParcelLast](AbcParcelLast.lean) | [AbcParcelPass](AbcParcelPass.lean) |
| [AbcParcelUnique](AbcParcelUnique.lean) | [AbcParcelLast](AbcParcelLast.lean) |
| [AbcParcelFront](AbcParcelFront.lean) | [AbcParcelLimit](AbcParcelLimit.lean), [AbcParcelUnique](AbcParcelUnique.lean) |
| [AbcParcelReturn](AbcParcelReturn.lean) | [AbcParcelFront](AbcParcelFront.lean) |
| [AbcParcelRead](AbcParcelRead.lean) | [AbcParcelReturn](AbcParcelReturn.lean) |
| [AbcParcelFive](AbcParcelFive.lean) | [AbcSmoothLaws](AbcSmoothLaws.lean) |
| [AbcParcelNine](AbcParcelNine.lean) | [AbcSmoothLaws](AbcSmoothLaws.lean) |
| [AbcParcelExample](AbcParcelExample.lean) | [AbcParcelRead](AbcParcelRead.lean), [AbcParcelFive](AbcParcelFive.lean), [AbcParcelNine](AbcParcelNine.lean) |
| [AbcParcelLaws](AbcParcelLaws.lean) | [AbcParcelExample](AbcParcelExample.lean) |
| [AbcLiftParity](AbcLiftParity.lean) | [AbcParcelLaws](AbcParcelLaws.lean) |
| [AbcOddPowerDivides](AbcOddPowerDivides.lean) | [AbcSliceLaws](AbcSliceLaws.lean) |
| [AbcRaisedSupport](AbcRaisedSupport.lean) | [AbcSliceLaws](AbcSliceLaws.lean) |
| [AbcRaisedExact](AbcRaisedExact.lean) | [AbcRaisedSupport](AbcRaisedSupport.lean) |
| [AbcRaisedRepeat](AbcRaisedRepeat.lean) | [AbcRaisedExact](AbcRaisedExact.lean) |
| [AbcRaisedHeight](AbcRaisedHeight.lean) | [AbcSliceLaws](AbcSliceLaws.lean) |
| [AbcRaisedData](AbcRaisedData.lean) | [AbcOddPowerDivides](AbcOddPowerDivides.lean), [AbcRaisedRepeat](AbcRaisedRepeat.lean), [AbcRaisedHeight](AbcRaisedHeight.lean) |
| [AbcLiftChain](AbcLiftChain.lean) | [AbcLiftParity](AbcLiftParity.lean), [AbcRaisedData](AbcRaisedData.lean) |
| [AbcLiftShare](AbcLiftShare.lean) | [AbcParcelLaws](AbcParcelLaws.lean) |
| [AbcLiftStep](AbcLiftStep.lean) | [AbcLiftShare](AbcLiftShare.lean) |
| [AbcLiftTrace](AbcLiftTrace.lean) | [AbcLiftStep](AbcLiftStep.lean), [AbcOddPowerDivides](AbcOddPowerDivides.lean) |
| [AbcLiftResidue](AbcLiftResidue.lean) | [AbcLiftTrace](AbcLiftTrace.lean), [AbcLiftParity](AbcLiftParity.lean), [AbcRaisedData](AbcRaisedData.lean) |
| [AbcLiftOnce](AbcLiftOnce.lean) | [AbcLiftResidue](AbcLiftResidue.lean) |
| [AbcLiftCount](AbcLiftCount.lean) | [AbcLiftOnce](AbcLiftOnce.lean) |
| [AbcLiftOrder](AbcLiftOrder.lean) | [AbcParcelLaws](AbcParcelLaws.lean), [AbcOddPowerDivides](AbcOddPowerDivides.lean) |
| [AbcLiftNew](AbcLiftNew.lean) | [AbcRaisedData](AbcRaisedData.lean), [AbcParcelLaws](AbcParcelLaws.lean) |
| [AbcLiftSize](AbcLiftSize.lean) | [AbcParcelLaws](AbcParcelLaws.lean) |
| [AbcLiftGain](AbcLiftGain.lean) | [AbcLiftChain](AbcLiftChain.lean), [AbcLiftCount](AbcLiftCount.lean), [AbcLiftOrder](AbcLiftOrder.lean), [AbcLiftNew](AbcLiftNew.lean), [AbcLiftSize](AbcLiftSize.lean) |
| [AbcLiftExcess](AbcLiftExcess.lean) | [AbcLiftCount](AbcLiftCount.lean), [AbcLiftNew](AbcLiftNew.lean) |
| [AbcLiftTally](AbcLiftTally.lean) | [AbcLiftExcess](AbcLiftExcess.lean) |
| [AbcLiftRecord](AbcLiftRecord.lean) | [AbcLiftGain](AbcLiftGain.lean), [AbcLiftTally](AbcLiftTally.lean) |
| [AbcLiftCost](AbcLiftCost.lean) | [AbcParcelLaws](AbcParcelLaws.lean) |
| [AbcLiftHeight](AbcLiftHeight.lean) | [AbcLiftCost](AbcLiftCost.lean), [AbcRaisedData](AbcRaisedData.lean) |
| [AbcLiftUniform](AbcLiftUniform.lean) | [AbcLiftHeight](AbcLiftHeight.lean), [AbcLiftTally](AbcLiftTally.lean) |
| [AbcLiftCross](AbcLiftCross.lean) | [AbcParcelLaws](AbcParcelLaws.lean) |
| [AbcLiftStop](AbcLiftStop.lean) | [AbcLiftUniform](AbcLiftUniform.lean), [AbcLiftCross](AbcLiftCross.lean) |
| [AbcLiftFront](AbcLiftFront.lean) | [AbcLiftStop](AbcLiftStop.lean) |
| [AbcLiftReturn](AbcLiftReturn.lean) | [AbcLiftFront](AbcLiftFront.lean) |
| [AbcLiftCube](AbcLiftCube.lean) | [AbcLiftGain](AbcLiftGain.lean) |
| [AbcLiftSeven](AbcLiftSeven.lean) | [AbcLiftGain](AbcLiftGain.lean), [AbcLiftCube](AbcLiftCube.lean) |
| [AbcLiftFortyNine](AbcLiftFortyNine.lean) | [AbcLiftCube](AbcLiftCube.lean) |
| [AbcLiftExampleBase](AbcLiftExampleBase.lean) | [AbcLiftGain](AbcLiftGain.lean) |
| [AbcLiftExample](AbcLiftExample.lean) | [AbcLiftSeven](AbcLiftSeven.lean), [AbcLiftFortyNine](AbcLiftFortyNine.lean), [AbcLiftExampleBase](AbcLiftExampleBase.lean), [AbcLiftUniform](AbcLiftUniform.lean) |
| [AbcLiftLaws](AbcLiftLaws.lean) | [AbcLiftRecord](AbcLiftRecord.lean), [AbcLiftReturn](AbcLiftReturn.lean), [AbcLiftExample](AbcLiftExample.lean) |
| [AbcFoldDifference](AbcFoldDifference.lean) | [AbcLiftLaws](AbcLiftLaws.lean) |
| [AbcFoldPower](AbcFoldPower.lean) | [AbcFoldDifference](AbcFoldDifference.lean) |
| [AbcFoldQuotient](AbcFoldQuotient.lean) | [AbcFoldPower](AbcFoldPower.lean) |
| [AbcFoldPeriod](AbcFoldPeriod.lean) | [AbcLiftLaws](AbcLiftLaws.lean) |
| [AbcFoldHit](AbcFoldHit.lean) | [AbcFoldPeriod](AbcFoldPeriod.lean), [AbcFoldPower](AbcFoldPower.lean) |
| [AbcFoldPair](AbcFoldPair.lean) | [AbcFoldHit](AbcFoldHit.lean) |
| [AbcFoldPrefix](AbcFoldPrefix.lean) | [AbcLiftLaws](AbcLiftLaws.lean) |
| [AbcFoldRough](AbcFoldRough.lean) | [AbcFoldPrefix](AbcFoldPrefix.lean) |
| [AbcFoldBase](AbcFoldBase.lean) | [AbcFoldPrefix](AbcFoldPrefix.lean) |
| [AbcFoldExact](AbcFoldExact.lean) | [AbcFoldPair](AbcFoldPair.lean), [AbcFoldRough](AbcFoldRough.lean), [AbcFoldBase](AbcFoldBase.lean) |
| [AbcRaisedBudget](AbcRaisedBudget.lean) | [AbcRaisedHeight](AbcRaisedHeight.lean) |
| [AbcRaisedCompare](AbcRaisedCompare.lean) | [AbcRaisedBudget](AbcRaisedBudget.lean) |
| [AbcFoldTransfer](AbcFoldTransfer.lean) | [AbcFoldPower](AbcFoldPower.lean), [AbcRaisedCompare](AbcRaisedCompare.lean) |
| [AbcFoldTrial](AbcFoldTrial.lean) | [AbcFoldExact](AbcFoldExact.lean), [AbcFoldTransfer](AbcFoldTransfer.lean) |
| [AbcFoldRoots](AbcFoldRoots.lean) | [AbcFoldTrial](AbcFoldTrial.lean) |
| [AbcFoldResidue](AbcFoldResidue.lean) | [AbcFoldQuotient](AbcFoldQuotient.lean), [AbcFoldRoots](AbcFoldRoots.lean) |
| [AbcFoldSplit](AbcFoldSplit.lean) | [AbcFoldTrial](AbcFoldTrial.lean) |
| [AbcFoldFresh](AbcFoldFresh.lean) | [AbcFoldQuotient](AbcFoldQuotient.lean), [AbcFoldRoots](AbcFoldRoots.lean) |
| [AbcFoldRecord](AbcFoldRecord.lean) | [AbcFoldResidue](AbcFoldResidue.lean), [AbcFoldSplit](AbcFoldSplit.lean), [AbcFoldFresh](AbcFoldFresh.lean) |
| [AbcFoldWitness](AbcFoldWitness.lean) | [AbcFoldRecord](AbcFoldRecord.lean) |
| [AbcFoldOrder](AbcFoldOrder.lean) | [AbcFoldRecord](AbcFoldRecord.lean) |
| [AbcFoldKeep](AbcFoldKeep.lean) | [AbcFoldWitness](AbcFoldWitness.lean), [AbcFoldOrder](AbcFoldOrder.lean) |
| [AbcFoldPeel](AbcFoldPeel.lean) | [AbcFoldRecord](AbcFoldRecord.lean) |
| [AbcFoldTest](AbcFoldTest.lean) | [AbcFoldRecord](AbcFoldRecord.lean) |
| [AbcFoldFermat](AbcFoldFermat.lean) | [AbcFoldKeep](AbcFoldKeep.lean), [AbcFoldPeel](AbcFoldPeel.lean), [AbcFoldTest](AbcFoldTest.lean) |
| [AbcFoldReading](AbcFoldReading.lean) | [AbcFoldFermat](AbcFoldFermat.lean) |
| [AbcFoldAttach](AbcFoldAttach.lean) | [AbcFoldRecord](AbcFoldRecord.lean) |
| [AbcFoldSource](AbcFoldSource.lean) | [AbcFoldReading](AbcFoldReading.lean), [AbcFoldAttach](AbcFoldAttach.lean) |
| [AbcFoldRange](AbcFoldRange.lean) | [AbcFoldRoots](AbcFoldRoots.lean) |
| [AbcFoldRatio](AbcFoldRatio.lean) | [AbcFoldRange](AbcFoldRange.lean) |
| [AbcFoldTail](AbcFoldTail.lean) | [AbcFoldTrial](AbcFoldTrial.lean) |
| [AbcFoldExchange](AbcFoldExchange.lean) | [AbcFoldTail](AbcFoldTail.lean) |
| [AbcFoldSlack](AbcFoldSlack.lean) | [AbcFoldTail](AbcFoldTail.lean) |
| [AbcFoldMeasure](AbcFoldMeasure.lean) | [AbcFoldRecord](AbcFoldRecord.lean), [AbcFoldRatio](AbcFoldRatio.lean), [AbcFoldExchange](AbcFoldExchange.lean), [AbcFoldSlack](AbcFoldSlack.lean) |
| [AbcFoldLimit](AbcFoldLimit.lean) | [AbcFoldTail](AbcFoldTail.lean) |
| [AbcFoldBound](AbcFoldBound.lean) | [AbcFoldMeasure](AbcFoldMeasure.lean), [AbcFoldLimit](AbcFoldLimit.lean) |
| [AbcRaisedPair](AbcRaisedPair.lean) | [AbcSliceLaws](AbcSliceLaws.lean) |
| [AbcRaisedRoot](AbcRaisedRoot.lean) | [AbcRaisedPair](AbcRaisedPair.lean) |
| [AbcRaisedTransfer](AbcRaisedTransfer.lean) | [AbcRaisedCompare](AbcRaisedCompare.lean), [AbcRaisedData](AbcRaisedData.lean) |
| [AbcRaisedDescent](AbcRaisedDescent.lean) | [AbcRaisedRoot](AbcRaisedRoot.lean), [AbcRaisedTransfer](AbcRaisedTransfer.lean) |
| [AbcFoldCost](AbcFoldCost.lean) | [AbcFoldTransfer](AbcFoldTransfer.lean), [AbcRaisedDescent](AbcRaisedDescent.lean) |
| [AbcFoldOuter](AbcFoldOuter.lean) | [AbcLiftLaws](AbcLiftLaws.lean) |
| [AbcFoldInnerData](AbcFoldInnerData.lean) | [AbcLiftLaws](AbcLiftLaws.lean) |
| [AbcFoldInner](AbcFoldInner.lean) | [AbcFoldInnerData](AbcFoldInnerData.lean) |
| [AbcFoldCollect](AbcFoldCollect.lean) | [AbcFoldOuter](AbcFoldOuter.lean), [AbcFoldInner](AbcFoldInner.lean) |
| [AbcFoldSend](AbcFoldSend.lean) | [AbcFoldPair](AbcFoldPair.lean), [AbcFoldCost](AbcFoldCost.lean), [AbcFoldCollect](AbcFoldCollect.lean) |
| [AbcFoldMinimumTest](AbcFoldMinimumTest.lean) | [AbcFoldPeriod](AbcFoldPeriod.lean) |
| [AbcFoldMinimum](AbcFoldMinimum.lean) | [AbcFoldMinimumTest](AbcFoldMinimumTest.lean) |
| [AbcFoldLower](AbcFoldLower.lean) | [AbcFoldTrial](AbcFoldTrial.lean) |
| [AbcFoldReturn](AbcFoldReturn.lean) | [AbcFoldSend](AbcFoldSend.lean), [AbcFoldMinimum](AbcFoldMinimum.lean), [AbcFoldLower](AbcFoldLower.lean), [AbcFoldTail](AbcFoldTail.lean) |
| [AbcFoldDemand](AbcFoldDemand.lean) | [AbcFoldBound](AbcFoldBound.lean), [AbcFoldReturn](AbcFoldReturn.lean) |
| [AbcFoldTarget](AbcFoldTarget.lean) | [AbcFoldDemand](AbcFoldDemand.lean) |
| [AbcFoldPrime](AbcFoldPrime.lean) | [AbcFoldSource](AbcFoldSource.lean), [AbcFoldTarget](AbcFoldTarget.lean) |
| [AbcFoldUnique](AbcFoldUnique.lean) | [AbcFoldRecord](AbcFoldRecord.lean) |
| [AbcFoldLaws](AbcFoldLaws.lean) | [AbcFoldPrime](AbcFoldPrime.lean), [AbcFoldUnique](AbcFoldUnique.lean) |
| [AbcDirectStep](AbcDirectStep.lean) | [AbcFoldLaws](AbcFoldLaws.lean) |
| [AbcDirectRepeat](AbcDirectRepeat.lean) | [AbcFoldLaws](AbcFoldLaws.lean) |
| [AbcDirectScale](AbcDirectScale.lean) | [AbcFoldLaws](AbcFoldLaws.lean) |
| [AbcDirectData](AbcDirectData.lean) | [AbcDirectStep](AbcDirectStep.lean), [AbcDirectRepeat](AbcDirectRepeat.lean), [AbcDirectScale](AbcDirectScale.lean) |
| [AbcDirectFresh](AbcDirectFresh.lean) | [AbcFoldLaws](AbcFoldLaws.lean) |
| [AbcDirectApart](AbcDirectApart.lean) | [AbcDirectFresh](AbcDirectFresh.lean) |
| [AbcDirectChain](AbcDirectChain.lean) | [AbcDirectData](AbcDirectData.lean), [AbcDirectApart](AbcDirectApart.lean) |
| [AbcDirectAll](AbcDirectAll.lean) | [AbcDirectChain](AbcDirectChain.lean) |
| [AbcDirectLight](AbcDirectLight.lean) | [AbcFoldLaws](AbcFoldLaws.lean) |
| [AbcDirectRange](AbcDirectRange.lean) | [AbcDirectData](AbcDirectData.lean), [AbcDirectLight](AbcDirectLight.lean) |
| [AbcDirectSplit](AbcDirectSplit.lean) | [AbcFoldLaws](AbcFoldLaws.lean) |
| [AbcDirectReading](AbcDirectReading.lean) | [AbcDirectData](AbcDirectData.lean), [AbcDirectFresh](AbcDirectFresh.lean), [AbcDirectSplit](AbcDirectSplit.lean) |
| [AbcDirectExample](AbcDirectExample.lean) | [AbcDirectReading](AbcDirectReading.lean) |
| [AbcDirectOrder](AbcDirectOrder.lean) | [AbcDirectData](AbcDirectData.lean) |
| [AbcDirectFilter](AbcDirectFilter.lean) | [AbcDirectData](AbcDirectData.lean) |
| [AbcDirectJoin](AbcDirectJoin.lean) | [AbcFoldLaws](AbcFoldLaws.lean) |
| [AbcDirectHit](AbcDirectHit.lean) | [AbcDirectFilter](AbcDirectFilter.lean), [AbcDirectChain](AbcDirectChain.lean), [AbcDirectJoin](AbcDirectJoin.lean) |
| [AbcDirectUnion](AbcDirectUnion.lean) | [AbcDirectHit](AbcDirectHit.lean) |
| [AbcDirectProbe](AbcDirectProbe.lean) | [AbcDirectUnion](AbcDirectUnion.lean), [AbcDirectReading](AbcDirectReading.lean) |
| [AbcDirectCommon](AbcDirectCommon.lean) | [AbcDirectProbe](AbcDirectProbe.lean) |
| [AbcDirectSquare](AbcDirectSquare.lean) | [AbcDirectCommon](AbcDirectCommon.lean) |
| [AbcDirectMirror](AbcDirectMirror.lean) | [AbcDirectReading](AbcDirectReading.lean) |
| [AbcDirectAbsorb](AbcDirectAbsorb.lean) | [AbcFoldLaws](AbcFoldLaws.lean) |
| [AbcDirectRoot](AbcDirectRoot.lean) | [AbcFoldLaws](AbcFoldLaws.lean) |
| [AbcDirectThreshold](AbcDirectThreshold.lean) | [AbcDirectAbsorb](AbcDirectAbsorb.lean), [AbcDirectRoot](AbcDirectRoot.lean), [AbcDirectData](AbcDirectData.lean) |
| [AbcDirectTest](AbcDirectTest.lean) | [AbcDirectCommon](AbcDirectCommon.lean), [AbcDirectThreshold](AbcDirectThreshold.lean) |
| [AbcDirectReturn](AbcDirectReturn.lean) | [AbcDirectTest](AbcDirectTest.lean) |
| [AbcDirectLow](AbcDirectLow.lean) | [AbcDirectReturn](AbcDirectReturn.lean) |
| [AbcDirectHigh](AbcDirectHigh.lean) | [AbcDirectMirror](AbcDirectMirror.lean), [AbcDirectLow](AbcDirectLow.lean) |
| [AbcDirectRare](AbcDirectRare.lean) | [AbcDirectOrder](AbcDirectOrder.lean), [AbcDirectSquare](AbcDirectSquare.lean), [AbcDirectHigh](AbcDirectHigh.lean) |
| [AbcDirectRestricted](AbcDirectRestricted.lean) | [AbcDirectRare](AbcDirectRare.lean) |
| [AbcDirectPeriod](AbcDirectPeriod.lean) | [AbcDirectReading](AbcDirectReading.lean) |
| [AbcDirectTall](AbcDirectTall.lean) | [AbcDirectReading](AbcDirectReading.lean), [AbcDirectPeriod](AbcDirectPeriod.lean) |
| [AbcDirectWitness](AbcDirectWitness.lean) | [AbcDirectRestricted](AbcDirectRestricted.lean), [AbcDirectTall](AbcDirectTall.lean) |
| [AbcDirectLaws](AbcDirectLaws.lean) | [AbcDirectAll](AbcDirectAll.lean), [AbcDirectRange](AbcDirectRange.lean), [AbcDirectExample](AbcDirectExample.lean), [AbcDirectWitness](AbcDirectWitness.lean) |
| [AbcWindowZero](AbcWindowZero.lean) | [AbcDirectLaws](AbcDirectLaws.lean) |
| [AbcWindowClock](AbcWindowClock.lean) | [AbcWindowZero](AbcWindowZero.lean) |
| [AbcWindowProduct](AbcWindowProduct.lean) | [AbcDirectLaws](AbcDirectLaws.lean) |
| [AbcWindowSplit](AbcWindowSplit.lean) | [AbcDirectLaws](AbcDirectLaws.lean) |
| [AbcWindowReading](AbcWindowReading.lean) | [AbcWindowClock](AbcWindowClock.lean), [AbcWindowProduct](AbcWindowProduct.lean), [AbcWindowSplit](AbcWindowSplit.lean) |
| [AbcWindowProject](AbcWindowProject.lean) | [AbcWindowReading](AbcWindowReading.lean) |
| [AbcWindowHit](AbcWindowHit.lean) | [AbcWindowClock](AbcWindowClock.lean) |
| [AbcWindowTest](AbcWindowTest.lean) | [AbcWindowHit](AbcWindowHit.lean) |
| [AbcWindowEarly](AbcWindowEarly.lean) | [AbcWindowTest](AbcWindowTest.lean) |
| [AbcWindowLaws](AbcWindowLaws.lean) | [AbcWindowProject](AbcWindowProject.lean), [AbcWindowEarly](AbcWindowEarly.lean) |
| [AbcBandCube](AbcBandCube.lean) | [AbcWindowLaws](AbcWindowLaws.lean) |
| [AbcBandDegree](AbcBandDegree.lean) | [AbcWindowLaws](AbcWindowLaws.lean) |
| [AbcBandRoom](AbcBandRoom.lean) | [AbcWindowLaws](AbcWindowLaws.lean) |
| [AbcBandFactors](AbcBandFactors.lean) | [AbcBandRoom](AbcBandRoom.lean), [AbcBandCube](AbcBandCube.lean), [AbcBandDegree](AbcBandDegree.lean) |
| [AbcBandMixed](AbcBandMixed.lean) | [AbcWindowLaws](AbcWindowLaws.lean) |
| [AbcBandPair](AbcBandPair.lean) | [AbcWindowLaws](AbcWindowLaws.lean) |
| [AbcBandShort](AbcBandShort.lean) | [AbcWindowLaws](AbcWindowLaws.lean) |
| [AbcBandLower](AbcBandLower.lean) | [AbcBandMixed](AbcBandMixed.lean), [AbcBandPair](AbcBandPair.lean), [AbcBandShort](AbcBandShort.lean) |
| [AbcBandSplit](AbcBandSplit.lean) | [AbcBandLower](AbcBandLower.lean) |
| [AbcBandMultiple](AbcBandMultiple.lean) | [AbcBandSplit](AbcBandSplit.lean) |
| [AbcBandRange](AbcBandRange.lean) | [AbcWindowLaws](AbcWindowLaws.lean) |
| [AbcBandRangeBound](AbcBandRangeBound.lean) | [AbcWindowLaws](AbcWindowLaws.lean) |
| [AbcBandFamily](AbcBandFamily.lean) | [AbcBandMultiple](AbcBandMultiple.lean), [AbcBandRange](AbcBandRange.lean), [AbcBandRangeBound](AbcBandRangeBound.lean) |
| [AbcBandGcd](AbcBandGcd.lean) | [AbcWindowLaws](AbcWindowLaws.lean) |
| [AbcBandLimit](AbcBandLimit.lean) | [AbcBandFactors](AbcBandFactors.lean) |
| [AbcBandReading](AbcBandReading.lean) | [AbcBandGcd](AbcBandGcd.lean), [AbcBandLimit](AbcBandLimit.lean) |
| [AbcBandTransfer](AbcBandTransfer.lean) | [AbcBandReading](AbcBandReading.lean) |
| [AbcBandTest](AbcBandTest.lean) | [AbcBandTransfer](AbcBandTransfer.lean) |
| [AbcBandLinear](AbcBandLinear.lean) | [AbcBandLimit](AbcBandLimit.lean) |
| [AbcBandLaws](AbcBandLaws.lean) | [AbcBandTest](AbcBandTest.lean), [AbcBandFamily](AbcBandFamily.lean), [AbcBandLinear](AbcBandLinear.lean) |
| [AbcCommonColumn](AbcCommonColumn.lean) | [AbcBandLaws](AbcBandLaws.lean) |
| [AbcCommonHeight](AbcCommonHeight.lean) | [AbcCommonColumn](AbcCommonColumn.lean) |
| [AbcCommonLinear](AbcCommonLinear.lean) | [AbcCommonHeight](AbcCommonHeight.lean) |
| [AbcCommonLaws](AbcCommonLaws.lean) | [AbcCommonLinear](AbcCommonLinear.lean) |
| [AbcQuietLower](AbcQuietLower.lean) | [AbcCommonLaws](AbcCommonLaws.lean) |
| [AbcColumnMotion](AbcColumnMotion.lean) | [AbcQuietLower](AbcQuietLower.lean) |
| [AbcColumnUnit](AbcColumnUnit.lean) | [AbcColumnMotion](AbcColumnMotion.lean) |
| [AbcColumnNine](AbcColumnNine.lean) | [AbcQuietLower](AbcQuietLower.lean), [AbcParcelNine](AbcParcelNine.lean) |
| [AbcColumnTurn](AbcColumnTurn.lean) | [AbcQuietLower](AbcQuietLower.lean) |
| [AbcColumnContrast](AbcColumnContrast.lean) | [AbcColumnUnit](AbcColumnUnit.lean), [AbcColumnNine](AbcColumnNine.lean), [AbcColumnTurn](AbcColumnTurn.lean) |
| [AbcDistinct](AbcDistinct.lean) | [AbcSpend](AbcSpend.lean), [AbcOddLength](AbcOddLength.lean) |
| [AbcLargeExamples](AbcLargeExamples.lean) | [AbcLargeTerm](AbcLargeTerm.lean), [AbcLengthSupply](AbcLengthSupply.lean) |
| [AbcDistinctLaws](AbcDistinctLaws.lean) | [AbcDistinct](AbcDistinct.lean), [AbcLargeExamples](AbcLargeExamples.lean) |
| [AbcFirstGcd](AbcFirstGcd.lean) | [AbcColumnContrast](AbcColumnContrast.lean) |
| [AbcQuietDecide](AbcQuietDecide.lean) | [AbcCommonLaws](AbcCommonLaws.lean) |
| [AbcFirstInput](AbcFirstInput.lean) | [AbcFirstGcd](AbcFirstGcd.lean), [AbcQuietDecide](AbcQuietDecide.lean) |
| [AbcFirstLeast](AbcFirstLeast.lean) | [AbcFirstInput](AbcFirstInput.lean) |
| [AbcFirstResidual](AbcFirstResidual.lean) | [AbcColumnContrast](AbcColumnContrast.lean) |
| [AbcFirstJump](AbcFirstJump.lean) | [AbcFirstLeast](AbcFirstLeast.lean), [AbcFirstResidual](AbcFirstResidual.lean) |
| [AbcFirstFixed](AbcFirstFixed.lean) | [AbcFirstLeast](AbcFirstLeast.lean) |
| [AbcFirstBranch](AbcFirstBranch.lean) | [AbcColumnContrast](AbcColumnContrast.lean) |
| [AbcLayerMove](AbcLayerMove.lean) | [AbcFirstBranch](AbcFirstBranch.lean) |
| [AbcFirstCoprime](AbcFirstCoprime.lean) | [AbcColumnContrast](AbcColumnContrast.lean) |
| [AbcFirstRoom](AbcFirstRoom.lean) | [AbcColumnContrast](AbcColumnContrast.lean) |
| [AbcFirstEnvelope](AbcFirstEnvelope.lean) | [AbcColumnContrast](AbcColumnContrast.lean) |
| [AbcFirstGrowth](AbcFirstGrowth.lean) | [AbcLayerMove](AbcLayerMove.lean), [AbcFirstCoprime](AbcFirstCoprime.lean), [AbcFirstRoom](AbcFirstRoom.lean), [AbcFirstEnvelope](AbcFirstEnvelope.lean) |
| [AbcFirstTower](AbcFirstTower.lean) | [AbcFirstGrowth](AbcFirstGrowth.lean), [AbcQuietDecide](AbcQuietDecide.lean) |
| [AbcFirstSmallScale](AbcFirstSmallScale.lean) | [AbcFirstBranch](AbcFirstBranch.lean) |
| [AbcFirstSmall](AbcFirstSmall.lean) | [AbcFirstSmallScale](AbcFirstSmallScale.lean) |
| [AbcFirstNarrow](AbcFirstNarrow.lean) | [AbcColumnContrast](AbcColumnContrast.lean) |
| [AbcFirstCluster](AbcFirstCluster.lean) | [AbcFirstTower](AbcFirstTower.lean), [AbcFirstSmall](AbcFirstSmall.lean), [AbcFirstNarrow](AbcFirstNarrow.lean) |
| [AbcFirstCube](AbcFirstCube.lean) | [AbcFirstCluster](AbcFirstCluster.lean) |
| [AbcFirstLocal](AbcFirstLocal.lean) | [AbcFirstCluster](AbcFirstCluster.lean) |
| [AbcQuietBlock](AbcQuietBlock.lean) | [AbcQuietDecide](AbcQuietDecide.lean) |
| [AbcQuietPool](AbcQuietPool.lean) | [AbcCommonLaws](AbcCommonLaws.lean) |
| [AbcQuietSide](AbcQuietSide.lean) | [AbcCommonLaws](AbcCommonLaws.lean) |
| [AbcQuietCodes](AbcQuietCodes.lean) | [AbcQuietPool](AbcQuietPool.lean), [AbcQuietSide](AbcQuietSide.lean) |
| [AbcQuietPowers](AbcQuietPowers.lean) | [AbcQuietCodes](AbcQuietCodes.lean) |
| [AbcQuietIndices](AbcQuietIndices.lean) | [AbcQuietPowers](AbcQuietPowers.lean) |
| [AbcQuietScale](AbcQuietScale.lean) | [AbcQuietIndices](AbcQuietIndices.lean) |
| [AbcQuietInterval](AbcQuietInterval.lean) | [AbcQuietBlock](AbcQuietBlock.lean), [AbcQuietLower](AbcQuietLower.lean), [AbcQuietScale](AbcQuietScale.lean) |
| [AbcQuietLaws](AbcQuietLaws.lean) | [AbcQuietInterval](AbcQuietInterval.lean) |
| [AbcMirrorProduct](AbcMirrorProduct.lean) | [AbcQuietLaws](AbcQuietLaws.lean) |
| [AbcFirstProduct](AbcFirstProduct.lean) | [AbcMirrorProduct](AbcMirrorProduct.lean) |
| [AbcFirstBound](AbcFirstBound.lean) | [AbcFirstProduct](AbcFirstProduct.lean), [AbcFirstLeast](AbcFirstLeast.lean) |
| [AbcFirstPolynomial](AbcFirstPolynomial.lean) | [AbcFirstLocal](AbcFirstLocal.lean), [AbcFirstBound](AbcFirstBound.lean) |
| [AbcFirstExample](AbcFirstExample.lean) | [AbcFirstPolynomial](AbcFirstPolynomial.lean) |
| [AbcFirstLaws](AbcFirstLaws.lean) | [AbcFirstJump](AbcFirstJump.lean), [AbcFirstFixed](AbcFirstFixed.lean), [AbcFirstCube](AbcFirstCube.lean), [AbcFirstExample](AbcFirstExample.lean) |
| [AbcFanCount](AbcFanCount.lean) | [AbcFirstLaws](AbcFirstLaws.lean) |
| [AbcFanLift](AbcFanLift.lean) | [AbcFirstLaws](AbcFirstLaws.lean) |
| [AbcFanSplit](AbcFanSplit.lean) | [AbcFirstLaws](AbcFirstLaws.lean) |
| [AbcFanScale](AbcFanScale.lean) | [AbcFanLift](AbcFanLift.lean), [AbcFanSplit](AbcFanSplit.lean) |
| [AbcFanRun](AbcFanRun.lean) | [AbcFanScale](AbcFanScale.lean) |
| [AbcFanStep](AbcFanStep.lean) | [AbcFanRun](AbcFanRun.lean) |
| [AbcFanPower](AbcFanPower.lean) | [AbcFanStep](AbcFanStep.lean) |
| [AbcFanStart](AbcFanStart.lean) | [AbcFanPower](AbcFanPower.lean) |
| [AbcFanForce](AbcFanForce.lean) | [AbcFanStart](AbcFanStart.lean) |
| [AbcFanDivisor](AbcFanDivisor.lean) | [AbcFanForce](AbcFanForce.lean), [AbcFanCount](AbcFanCount.lean) |
| [AbcFanIndex](AbcFanIndex.lean) | [AbcFirstLaws](AbcFirstLaws.lean) |
| [AbcFanTest](AbcFanTest.lean) | [AbcFanDivisor](AbcFanDivisor.lean) |
| [AbcFanReturn](AbcFanReturn.lean) | [AbcFanTest](AbcFanTest.lean), [AbcFanIndex](AbcFanIndex.lean) |
| [AbcFanMany](AbcFanMany.lean) | [AbcFanReturn](AbcFanReturn.lean) |
| [AbcFanLaws](AbcFanLaws.lean) | [AbcFanMany](AbcFanMany.lean) |
| [AbcReturnSplit](AbcReturnSplit.lean) | [AbcFanLaws](AbcFanLaws.lean) |
| [AbcReturnDecide](AbcReturnDecide.lean) | [AbcFanLaws](AbcFanLaws.lean) |
| [AbcReturnJoin](AbcReturnJoin.lean) | [AbcReturnSplit](AbcReturnSplit.lean), [AbcReturnDecide](AbcReturnDecide.lean) |
| [AbcReturnPrefix](AbcReturnPrefix.lean) | [AbcReturnJoin](AbcReturnJoin.lean) |
| [AbcReturnPart](AbcReturnPart.lean) | [AbcReturnPrefix](AbcReturnPrefix.lean) |
| [AbcReturnMaximum](AbcReturnMaximum.lean) | [AbcReturnPart](AbcReturnPart.lean) |
| [AbcNormRoot](AbcNormRoot.lean) | [AbcRightLaws](AbcRightLaws.lean) |
| [AbcNormLaws](AbcNormLaws.lean) | [AbcNormRoot](AbcNormRoot.lean) |
| [AbcReturnSquare](AbcReturnSquare.lean) | [AbcReturnMaximum](AbcReturnMaximum.lean), [AbcNormLaws](AbcNormLaws.lean), [AbcTurnUniform](AbcTurnUniform.lean) |
| [AbcReturnEscape](AbcReturnEscape.lean) | [AbcReturnSquare](AbcReturnSquare.lean) |
| [AbcReturnLaws](AbcReturnLaws.lean) | [AbcReturnEscape](AbcReturnEscape.lean) |
| [AbcTriViews](AbcTriViews.lean) | [AbcReturnLaws](AbcReturnLaws.lean) |
| [AbcTriCodes](AbcTriCodes.lean) | [AbcTriViews](AbcTriViews.lean), [AbcQuietCodes](AbcQuietCodes.lean) |
| [AbcTriTest](AbcTriTest.lean) | [AbcReturnLaws](AbcReturnLaws.lean) |
| [AbcTriSmall](AbcTriSmall.lean) | [AbcReturnLaws](AbcReturnLaws.lean) |
| [AbcTriFit](AbcTriFit.lean) | [AbcTriTest](AbcTriTest.lean), [AbcTriSmall](AbcTriSmall.lean), [AbcTriViews](AbcTriViews.lean) |
| [AbcTriPool](AbcTriPool.lean) | [AbcTriCodes](AbcTriCodes.lean), [AbcTriFit](AbcTriFit.lean) |
| [AbcTriCount](AbcTriCount.lean) | [AbcTriPool](AbcTriPool.lean) |
| [AbcTriPowers](AbcTriPowers.lean) | [AbcQuietPowers](AbcQuietPowers.lean) |
| [AbcTriScale](AbcTriScale.lean) | [AbcTriCount](AbcTriCount.lean), [AbcTriPowers](AbcTriPowers.lean) |
| [AbcTriCube](AbcTriCube.lean) | [AbcTriScale](AbcTriScale.lean) |
| [AbcTriPrefix](AbcTriPrefix.lean) | [AbcTriTest](AbcTriTest.lean) |
| [AbcTriReturn](AbcTriReturn.lean) | [AbcTriCube](AbcTriCube.lean), [AbcTriPrefix](AbcTriPrefix.lean) |
| [AbcTriUniform](AbcTriUniform.lean) | [AbcTriTest](AbcTriTest.lean) |
| [AbcTriShort](AbcTriShort.lean) | [AbcTriUniform](AbcTriUniform.lean) |
| [AbcTriLaws](AbcTriLaws.lean) | [AbcTriReturn](AbcTriReturn.lean), [AbcTriShort](AbcTriShort.lean) |
| [AbcMirrorForm](AbcMirrorForm.lean) | [AbcTriLaws](AbcTriLaws.lean) |
| [AbcMirrorSupport](AbcMirrorSupport.lean) | [AbcTriLaws](AbcTriLaws.lean) |
| [AbcMirrorImage](AbcMirrorImage.lean) | [AbcMirrorForm](AbcMirrorForm.lean), [AbcMirrorSupport](AbcMirrorSupport.lean) |
| [AbcMirrorPair](AbcMirrorPair.lean) | [AbcTriLaws](AbcTriLaws.lean) |
| [AbcMirrorEven](AbcMirrorEven.lean) | [AbcMirrorPair](AbcMirrorPair.lean) |
| [AbcMirrorOdd](AbcMirrorOdd.lean) | [AbcTriLaws](AbcTriLaws.lean) |
| [AbcMirrorConstruct](AbcMirrorConstruct.lean) | [AbcMirrorImage](AbcMirrorImage.lean), [AbcMirrorEven](AbcMirrorEven.lean), [AbcMirrorOdd](AbcMirrorOdd.lean) |
| [AbcMirrorPower](AbcMirrorPower.lean) | [AbcTriLaws](AbcTriLaws.lean) |
| [AbcMirrorCompare](AbcMirrorCompare.lean) | [AbcMirrorConstruct](AbcMirrorConstruct.lean), [AbcMirrorPower](AbcMirrorPower.lean) |
| [AbcMirrorFailed](AbcMirrorFailed.lean) | [AbcMirrorCompare](AbcMirrorCompare.lean) |
| [AbcMirrorChoice](AbcMirrorChoice.lean) | [AbcMirrorCompare](AbcMirrorCompare.lean) |
| [AbcMirrorReturn](AbcMirrorReturn.lean) | [AbcMirrorChoice](AbcMirrorChoice.lean) |
| [AbcMirrorShort](AbcMirrorShort.lean) | [AbcMirrorReturn](AbcMirrorReturn.lean) |
| [AbcMirrorLaws](AbcMirrorLaws.lean) | [AbcMirrorFailed](AbcMirrorFailed.lean), [AbcMirrorShort](AbcMirrorShort.lean) |
| [AbcRayStep](AbcRayStep.lean) | [AbcMirrorLaws](AbcMirrorLaws.lean) |
| [AbcRayStart](AbcRayStart.lean) | [AbcMirrorLaws](AbcMirrorLaws.lean) |
| [AbcRayAxes](AbcRayAxes.lean) | [AbcRayStep](AbcRayStep.lean), [AbcRayStart](AbcRayStart.lean) |
| [AbcRayIndex](AbcRayIndex.lean) | [AbcRayAxes](AbcRayAxes.lean) |
| [AbcRayPrime](AbcRayPrime.lean) | [AbcMirrorLaws](AbcMirrorLaws.lean) |
| [AbcRayDivisors](AbcRayDivisors.lean) | [AbcRayAxes](AbcRayAxes.lean), [AbcRayPrime](AbcRayPrime.lean) |
| [AbcRayInput](AbcRayInput.lean) | [AbcRayDivisors](AbcRayDivisors.lean) |
| [AbcRayForce](AbcRayForce.lean) | [AbcRayIndex](AbcRayIndex.lean), [AbcRayInput](AbcRayInput.lean) |
| [AbcRayJump](AbcRayJump.lean) | [AbcMirrorLaws](AbcMirrorLaws.lean) |
| [AbcRayTest](AbcRayTest.lean) | [AbcRayForce](AbcRayForce.lean), [AbcRayJump](AbcRayJump.lean) |
| [AbcRayBirth](AbcRayBirth.lean) | [AbcRayJump](AbcRayJump.lean) |
| [AbcRayNine](AbcRayNine.lean) | [AbcRayTest](AbcRayTest.lean), [AbcRayBirth](AbcRayBirth.lean) |
| [AbcRayLaws](AbcRayLaws.lean) | [AbcRayNine](AbcRayNine.lean) |
| [AbcLayerProduct](AbcLayerProduct.lean) | [AbcRayLaws](AbcRayLaws.lean) |
| [AbcLayerPower](AbcLayerPower.lean) | [AbcRayLaws](AbcRayLaws.lean) |
| [AbcLayerPrefix](AbcLayerPrefix.lean) | [AbcLayerPower](AbcLayerPower.lean) |
| [AbcLayerRead](AbcLayerRead.lean) | [AbcLayerPrefix](AbcLayerPrefix.lean) |
| [AbcLayerSequence](AbcLayerSequence.lean) | [AbcLayerProduct](AbcLayerProduct.lean), [AbcLayerRead](AbcLayerRead.lean) |
| [AbcLayerLimit](AbcLayerLimit.lean) | [AbcRayLaws](AbcRayLaws.lean) |
| [AbcLayerPeak](AbcLayerPeak.lean) | [AbcLayerSequence](AbcLayerSequence.lean), [AbcLayerLimit](AbcLayerLimit.lean) |
| [AbcLayerWidth](AbcLayerWidth.lean) | [AbcRayLaws](AbcRayLaws.lean) |
| [AbcLayerBound](AbcLayerBound.lean) | [AbcRayLaws](AbcRayLaws.lean) |
| [AbcLayerSize](AbcLayerSize.lean) | [AbcLayerPeak](AbcLayerPeak.lean), [AbcLayerWidth](AbcLayerWidth.lean), [AbcLayerBound](AbcLayerBound.lean) |
| [AbcLayerForce](AbcLayerForce.lean) | [AbcLayerSequence](AbcLayerSequence.lean) |
| [AbcLayerNine](AbcLayerNine.lean) | [AbcLayerSize](AbcLayerSize.lean), [AbcLayerForce](AbcLayerForce.lean) |
| [AbcLayerTest](AbcLayerTest.lean) | [AbcLayerForce](AbcLayerForce.lean) |
| [AbcLayerLaws](AbcLayerLaws.lean) | [AbcLayerNine](AbcLayerNine.lean), [AbcLayerTest](AbcLayerTest.lean) |
| [AbcLateClass](AbcLateClass.lean) | [AbcLayerLaws](AbcLayerLaws.lean) |
| [AbcLateGap](AbcLateGap.lean) | [AbcLayerLaws](AbcLayerLaws.lean) |
| [AbcLateRadical](AbcLateRadical.lean) | [AbcLayerLaws](AbcLayerLaws.lean) |
| [AbcLateSelect](AbcLateSelect.lean) | [AbcLateGap](AbcLateGap.lean), [AbcLateRadical](AbcLateRadical.lean) |
| [AbcLateOdd](AbcLateOdd.lean) | [AbcLateSelect](AbcLateSelect.lean) |
| [AbcLateProduct](AbcLateProduct.lean) | [AbcLayerLaws](AbcLayerLaws.lean) |
| [AbcLateUpper](AbcLateUpper.lean) | [AbcLayerLaws](AbcLayerLaws.lean) |
| [AbcLateRange](AbcLateRange.lean) | [AbcLateOdd](AbcLateOdd.lean), [AbcLateProduct](AbcLateProduct.lean), [AbcLateUpper](AbcLateUpper.lean) |
| [AbcLateStage](AbcLateStage.lean) | [AbcLateRange](AbcLateRange.lean) |
| [AbcLateDecide](AbcLateDecide.lean) | [AbcLateStage](AbcLateStage.lean) |
| [AbcLateFinite](AbcLateFinite.lean) | [AbcLateDecide](AbcLateDecide.lean) |
| [AbcLateJoin](AbcLateJoin.lean) | [AbcLayerLaws](AbcLayerLaws.lean) |
| [AbcLateGood](AbcLateGood.lean) | [AbcLateClass](AbcLateClass.lean), [AbcLateFinite](AbcLateFinite.lean), [AbcLateJoin](AbcLateJoin.lean) |
| [AbcLateScan](AbcLateScan.lean) | [AbcLateGood](AbcLateGood.lean) |
| [AbcLateRow](AbcLateRow.lean) | [AbcLateScan](AbcLateScan.lean) |
| [AbcLateForce](AbcLateForce.lean) | [AbcLateRow](AbcLateRow.lean) |
| [AbcLateTest](AbcLateTest.lean) | [AbcLateForce](AbcLateForce.lean) |
| [AbcLateNine](AbcLateNine.lean) | [AbcLateForce](AbcLateForce.lean) |
| [AbcLateLaws](AbcLateLaws.lean) | [AbcLateTest](AbcLateTest.lean), [AbcLateNine](AbcLateNine.lean) |
| [AbcRaisedSparse](AbcRaisedSparse.lean) | [AbcRaisedPair](AbcRaisedPair.lean) |
| [AbcRaisedLaws](AbcRaisedLaws.lean) | [AbcRaisedDescent](AbcRaisedDescent.lean), [AbcRaisedSparse](AbcRaisedSparse.lean) |
| [AbcReturn](AbcReturn.lean) | [AbcNormLaws](AbcNormLaws.lean), [AbcDistinctLaws](AbcDistinctLaws.lean), [AbcRaisedLaws](AbcRaisedLaws.lean), [AbcLateLaws](AbcLateLaws.lean), [AbcQuietLaws](AbcQuietLaws.lean), [AbcCensusLaws](AbcCensusLaws.lean) |
| [AbcModel](AbcModel.lean) | [AbcReturn](AbcReturn.lean) |
