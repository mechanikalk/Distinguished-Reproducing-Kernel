# What a pair of reversed entries determines

[The selection theorem](RankSelection.lean#L70) takes an arbitrary function F on pairs of points with marks e, f and o. It uses two simultaneous conditions, [LocalReturn](../work-intrinsic-reflection/ReflectCell.lean#L85) and [UnitLaw](RankInput.lean#L55). It derives the closed compact comparison on paired points, the two phase labels and their normalized coordinate planes. It also recovers the original comparison's intrinsic chart, arithmetic, quadrance, spread, point logic and height comparison. The proof does not enumerate candidate geometries or assume an exhaustive list.

The two conditions are substantive. [Two explicit tables](RankBoundary.lean) distinguish which conclusions follow earlier. A table can already have four coordinates over its fixed scalars and lack the unit quarter-turn. Another has both turns and still misses a required observation.

## Reading the dimension from an asymmetric cell

Write K(x,y,z) for F(x,y) = z and P for Links K. In the following results assume only LocalReturn. This includes a probe frame, orbit separation, the global path equation and calibration of a comparison at the specified marks. It supplies [ReturnsAt](../work-intrinsic-reflection/ReflectCell.lean#L90). It has no analytic completion premise.

* [Reversal](RankCell.lean#L41) gives F(y,x) = F(x,y)† on the recovered axis. Conversely, if any axial scalar differs from its adjoint, [three consecutive probes](RankCell.lean#L48) detect an asymmetric entry in the unit column. A single arbitrary probe could lose information in the cube.
* [Splitting the pair](RankSplit.lean) gives a common fixed part and a nonzero skew direction i with i† = −i. Division of any skew remainder by i gives a fixed scalar. Every axial scalar is uniquely a + ib with a and b fixed by the adjoint. This step requires no unit norm for i.
* [The coordinate theorem](RankPlane.lean#L44) applies twice, once to each grid coordinate. Every quadruple of fixed scalars occurs, and two quadruples represent the same incidence row exactly when they agree componentwise. This concerns distinguishable rows. The marks are not numerical dimension inputs.
* With w = i i†, [the norm formula](RankPlane.lean#L79) gives N(a + ib) = a² + w b². It vanishes exactly at zero. [Changing direction](RankWeight.lean#L45) replaces w by w times a nonzero fixed square. [PlaneAt](RankAsymmetry.lean#L43) collects the coordinate and norm conclusions. [asymmetric_iff](RankAsymmetry.lean#L64) equates the existence of such a plane with the existence of an asymmetric cell.

All sums, products, division, adjoints and comparisons here are relations derived on the original axis. No field is provided to the selection proof. Fixed scalars have not been identified with the analytic real numbers.

## Detecting the unit direction

Under the same LocalReturn, the following are equivalent.

1. A central involution always has a central square root in the existing sense of action on rows.
2. There is an x with **F(F(x,e), F(e,x)) = o**.
3. There are x and y with **F(F(x,y), F(y,x)) = o**.

[loop_iff](RankLoop.lean#L62) says precisely which first labels solve the last equation. Reversing the inner pair gives the adjoint, so a zero outer comparison is incidence with that adjoint. Conversely every generator i is realized in the unit column. Choose the radial x satisfying 1 + x = i†. The [recovered cubic](RankLoop.lean#L42) gives (i†)³ = i. This proves [centre_loop](RankLoop.lean#L89) and [any_loop](RankLoop.lean#L101).

For **every** plane obtained above, [square_iff](RankAsymmetry.lean#L78) says that the equation has a solution exactly when w has a fixed square root. Dividing the skew direction by this root produces a unit direction. [two_labels](RankSelection.lean#L43) proves there are exactly two possible first labels once a solution exists. They are opposite adjoints, and both occur at axial inputs. The theorem does not count the number of inputs producing each label.

## Recovering the paired motions

A [readout](RankInput.lean#L43) uses the first label of a successful unit-column test as its seed. It still requires expression evaluation, a speed bound and jointly emitted samples with their adjoints. The motion relations in [Pass and Left](../work-intrinsic-motion/MotionChart.lean) preserve the labels on the entire table. For every finite prefix through a mark, a passing pair at offset c takes e on the left to c + z, where z satisfies the sample bounds. An assignment survives if some such pair realizes it at every prefix. The pair may vary.

[UnitLaw](RankInput.lean#L55) has two clauses.

1. Every readout has some offset where some image of e survives on the left.
2. For each axial zero cell F(x,y) = o, some readout at offset o has a unique surviving left image of e, equal to x or y.

The second clause, applied just at the unit and its incident partner, [forces a phase and excludes infinitesimals](RankRecover.lean#L42). To see the latter, translate a meeting point by a displacement invisible in all positive balls. A nonzero translated image would also survive. [Testing both signs](RankGerm.lean#L71) handles the exceptional translation to zero. The resulting separation applies to every readout. [one_pin](RankGerm.lean#L175) gives a second formulation in which only one trace requires a unique surviving image, with a separate rebasing condition on that trace.

The other axial zero cells give [visibility under the paired motions](RankRecover.lean#L49). [recover](RankRecover.lean#L65) proves the equivalence with the full paired motion law. Both relations of each returning chart, including the right action, are recovered. [repeats](RankEntry.lean#L45) transports the law through the finite iterations and relates membership to closure at the next stage.

The [standalone joint test](proofs/Datum.lean) uses only the implicit Init import. Its [input inventory](Inputs.md) has 117 declarations including 14 core ones, down from 123 in the motion checkpoint. The named predicates for right survival, chart return, regularity, inclusion and rebasing have disappeared from the input. The paired motions still enter the finite tests. The count measures dependencies of the formula, not logically independent premises.

## Verified obstructions and remaining work

[The twisted extension](RankTwist.lean#L148) uses the prior Pythagorean ground field and a t satisfying t² = 2. Neither t nor −t is a square because that would give a fourth root of 2 in this ground field. On pairs use u² = −t and conjugate u to −u. The norm a² + t b² is anisotropic and sums of two norms are norms. The construction proves the field laws including nonzero inversion. A square root of −1 would force a square root of t or a square root of −1 in the ground field. [twisted_table](RankBoundary.lean#L45) therefore gives an actual locally returning asymmetric comparison with four fixed coordinates, no successful reverse-label equation and no readout. Here the first clause of UnitLaw alone is vacuous.

[The untwisted example](RankBoundary.lean#L65) has successful reverse-label tests and excludes infinitesimals. It has a readout for which no image of e survives at any offset. This does not settle whether the second clause alone implies the first.

[Existence](RankEntry.lean#L60) of a table satisfying the joint test is equivalent to existence of a closed whole function table. Both remain open. The primitive symmetry principle alone has not supplied the joint test. [The logical consequence](RankEntry.lean#L41) remains WLPO for Boolean sequences. Identification with analytic CH² and CP² and unconditional existence of the complete geometry remain unproved.

## Kernel and membership audit

The 14 local mathematics modules have [60 named theorems and 13 generated proof helpers](theorems.json), plus eight definitions. Four definitions belong to the field witness, three formulate the joint test and one states the plane conclusion. The checker inventories every local mathematical declaration. The replay program, reader and probes serve as verification tools.

| Replay | Submitted declarations | Theorems | Additional kernel recursors |
| --- | ---: | ---: | ---: |
| Direct selection | 11,317 | 8,232 | 234 |
| Recovery of the paired motion law | 3,219 | 2,413 | 56 |
| Both obstructions | 12,228 | 8,877 | 242 |
| Combined | 12,538 | 9,124 | 243 |

[RankReplay](RankReplay.lean) starts each check with a fresh empty Lean 4.29.1 kernel environment at trust level zero. The submitted declarations contain no axioms or quotient primitives. The source build loads [37 older family-search modules](forbidden.txt) transitively. **No declaration from them enters any of the four proofs.** Neither Mathlib nor Drk is imported. The direct selection and recovery proofs are independent of the concrete field models. [Historical controls](probes/Scope.log) retain their original axiom reports.

After the combined check, every theorem has two further checked membership terms, one in the fixed incomplete table and one conditional on a whole realization. The recording rules themselves are included. The combined standalone export contains 31,029 kernel declarations including 27,372 proofs. Membership preserves hypotheses. It gives no independent proof of those hypotheses, and this work still relies on Lean's type theory and kernel.

[The standalone reader](proofs/Check.lean) compares the types and bodies of all 103 project declarations in the input with a fresh compilation of [Datum](proofs/Datum.lean). It checks the [direct](proofs/Direct.log) and [combined](proofs/Rank.log) exports without project imports. See the [audit](rank-audit.json), [dependency inventory](probes/declarations.jsonl), [build receipts](foundation-progress.json) and [preceding checkpoint](../work-intrinsic-motion/checkpoint.json).

Run these commands from this directory. The first needs just the proofs directory, Python and the pinned Lean installation. Set `RANK_LEAN_ROOT` to its directory if needed. The second checks both independent archived builds and their inputs. The third also rebuilds.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

To inspect the checked dependencies, run

```sh
python3 -B probes/query.py RankTest.select_rank --to RankTest.skew_division
python3 -B probes/query.py RankTest.recover --to RankTest.pinned_germ
python3 -B probes/query.py RankTest.twisted_table --to Twist.no_root
```
