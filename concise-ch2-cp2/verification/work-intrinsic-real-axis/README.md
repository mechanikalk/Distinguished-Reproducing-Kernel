# A constant centre on the real axis

[Selection theorem](AxisSelection.lean#L60) · [Exact premises](AxisBalls.lean#L66) · [Input inventory](Inputs.md) · [Proof inventory](theorems.json) · [Audit](foundation-progress.json)

**Given local return and copying, the full persistence question reduces to one geometric question on a single axis.** Can the same centre be added at every mark of each compatible list of shrinking balls while keeping the enlarged list compatible? Lean proves the equivalence in both directions. For any particular list, if such a centre exists, it is already forced by the symmetries of the entire table.

## What the test says

Start with an arbitrary type X, a table F taking two points to a point, and marks e, f, o. Write K for the graph of F and P for Links K. There is no list of candidate spaces. The three conditions are imposed together.

1. [Local return](../work-intrinsic-reflection/ReflectCell.lean#L85) uses the probe frame, separation of orbits, the path equation and one joint calibration.
2. [Copying](../work-intrinsic-extensions/ExtendInput.lean#L47) asks for some t. At offset o the surviving images of the pair (e,t), in either order across all readouts, must be exactly the axial pairs x,y with F(x,y) = o. An individual readout could still lack an image.
3. [Stationary](AxisBalls.lean#L62) asks for the constant centre above. A [printer](../work-native-intrinsic-limits/NativeFlowIndex.lean#L18) has an arbitrary state type, starting state, step and expression at each state. The [expressions](../work-native-projective-closure/NativeSeedTraceExpr.lean#L13) use zero and the relational shift, with both unit and imaginary slots interpreted as e. This quantifies over arbitrary such data, with no computability restriction. Each output at mark j centres an [incidence ball](../work-native-intrinsic-limits/NativeFlowTolerance.lean#L21) of squared radius 1/(j+1).

[Compatibility](AxisBalls.lean#L46) means that **no two balls can be disjoint**, including pairs at the same mark. Formally each overlap is double negated. A stationary extension replaces U(j,x) by U(j,x) ∨ x=z for a single axial z at every j, then applies exactly the same pair test. This asks for neither a chosen point per overlap nor a speed bound, convergence or uniqueness. Existence of z is substantive.

The [input trace](probes/Inputs.json) has 121 declarations. Of the 46 used by Stationary, 44 already occur in Copies. The two new predicates there are Compatible and Stationary. The joint test still uses readouts through Copies. Compared with the [previous test](../work-intrinsic-extensions/ExtendInput.lean#L57), Extends drops out and the new test is [provably equivalent](AxisRecover.lean#L68).

## What follows before assuming stationary extension

* [Unique centre](AxisSelection.lean#L45). Given local return and copying, every compatible constant extension has a unique centre z. The original centres converge to z, and every symmetry of the graph fixes z, including correspondences allowed to move the output label.
* [Fixed scalars](AxisFixed.lean#L46). A point is fixed by every such symmetry exactly when it has a [name](AxisName.lean#L47) or it is axial with a named incident partner. Having a name means being an axial centre for some compatible list printed using the unit alone, by [constant_iff](AxisStill.lean#L71). The proof uses coverage of one endpoint of each polar pair. It does not assert that both endpoints have direct names.

## How real centres control the whole table

* [Small displacements](AxisSlack.lean#L46). Located squared distances give a witnessed bound with extra room from a double-negated bound. [Two displacements](AxisRate.lean#L76) cost a factor of four in squared radius, then a factor of two for that extra room. No general double-negation elimination or choice is used.
* [Resampling](AxisThin.lean#L47). Read mark 32(n+1)−1 at stage n. This supplies the strict speed test with room to spare. The [new printer](AxisRefine.lean#L45) just iterates the old step. [Contact](AxisTouch.lean#L72) passes between the sampled and original lists. [Convergence](AxisLimit.lean#L45) holds for the original list.
* [Passage to flags](AxisLift.lean#L114) transports the real test. [Projection and recombination](AxisRows.lean#L45) use the real and rotated components of the observations. Each readout then has a common offset and a pair of images. This is [equivalent to Stationary](AxisRecover.lean#L46) under the first two conditions.
* [Exchanging comparisons](AxisRecover.lean#L78). For every readout, input pair and output label, passing every finite recomputation is equivalent to passing the persistent recomputation, exactly when Stationary holds under the first two conditions. [Selection](AxisSelection.lean#L60) recovers the whole comparison, arithmetic and measurements in IntrinsicChart, PointLogic, centre roots, a closed realized flag table, and agreement on fixed points across passing tables.
* [Return tower](AxisEntry.lean#L50). At a local frame, the same test recurs at every stage. Its equivalence with the starting test is recorded there. Recording the starting test itself at that stage is equivalent to closure at the next stage.

## What remains open

The [existence equivalence](AxisRecover.lean#L85) says a passing table exists exactly when a closed whole function table exists. Neither side has been proved unconditionally here. Deriving local return and copying from primitive invariance, establishing stationary extension, and identifying the analytic CH²/CP² pair remain open. The joint test implies [WLPO](../work-intrinsic-extensions/ExtendEntry.lean#L44) by the equivalence above. The statement that every Boolean sequence is all false or cannot be all false is a consequence with hypotheses.

## Verification

Two clean builds with Lean 4.29.1 produced identical audit reports. There are 44 theorems, six definitions and four compiler-generated matchers across 17 mathematical modules. [Scope checks](probes/Scope.log) include four historical controls that do use the three standard axioms. The ordinary import path includes [37 historical modules](forbidden.txt) used for family search. No declaration from them occurs in any of the four replayed sets. The builds import neither Mathlib nor Drk.

| Root | Submitted declarations | Theorems | Additional recursors |
| --- | ---: | ---: | ---: |
| select_axis | 11,830 | 8,665 | 235 |
| stationary_iff_extends | 11,349 | 8,275 | 233 |
| fixed_iff_names | 5,572 | 4,080 | 104 |
| All 44 together | 12,598 | 9,181 | 243 |

[Replay](AxisReplay.lean) starts each check in an empty kernel environment at trust level zero. The three individual roots have no field-model dependency. For every theorem in the combined set, two further proofs check membership in the fixed incomplete table and conditionally in every whole realization, including for the recording rules. [Recording](AxisEntry.lean#L66) preserves the hypotheses. It does not prove them or derive Lean's type theory.

Run these commands from this directory.

```sh
python3 -B check_entrypoint.py
python3 -B proofs/recheck.py
python3 -B probes/query.py RealAxis.select_axis --to RealAxis.compatible_speed
python3 -B probes/query.py RealAxis.fixed_iff_names --to RealAxis.Stationary
```

The last query should report no dependency path. Use `python3 -B check_entrypoint.py --rebuild` to compile again and regenerate the traces for comparison. The [standalone checker](proofs/Check.lean) needs only the files in `proofs/` and the pinned toolchain, configurable by `AXIS_LEAN_ROOT`. It compares 107 project declarations in the [input statement](proofs/Datum.lean) and checks the 121-declaration input closure. The direct and combined archives replay with zero imports and zero axioms in the target environment. The checker itself runs in Lean.
