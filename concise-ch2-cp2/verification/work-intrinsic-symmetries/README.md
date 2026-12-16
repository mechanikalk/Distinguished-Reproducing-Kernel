# Recovering coordinates from symmetries of the comparison table

Start with a type of points, a table `F : X → X → X`, and marks e, f, o. Write K(x,y,z) for F(x,y) = z. A symmetry is a relation D covering all points in both directions and preserving K when **all three** slots move together. D may have multiple representatives. Keeping z unchanged while moving the other two slots defines the additional property of exact label transport.

[The main theorem](SymSelection.lean#L41) derives the compact comparison on paired points, its basis and realization, the intrinsic chart, arithmetic, quadrance, spread and point logic. It also identifies the coordinate scalars as the points fixed by all symmetries. It uses the simultaneous conditions below on an arbitrary table. It makes no classification or exhaustiveness assumption.

## Which hypotheses do which work?

| Given | Proven consequence |
| --- | --- |
| [Local return](../work-intrinsic-reflection/ReflectCell.lean#L85) | Every other returning frame on this table has the same e and o. The points on the e-axis are exactly those fixed by all graph symmetries that preserve the labels. |
| Local return and [row coverage](SymInput.lean#L50) | Every column is checked. Two global orders occur. Fixed points of all graph symmetries support arithmetic, and their quadruples parametrize the distinguishable rows after a choice of phase. |
| Both conditions and a passing window for every readout | [The joint test](SymInput.lean#L56) is equivalent to the previous unit law together with local return. It gives the full selection result, including closure of every positive stage of the paired construction. |

Here local return already requires contrast, coverage, orientations and exchange in the probe frame, separation on the unit orbit, a path equation and one calibration. The [statement alone](proofs/Datum.lean) includes all their definitions. In particular, linked pairs of motions still enter the probe frame. No field or target geometry is an input.

## Reading the symmetry directly

1. [The axis](SymRadial.lean) is recovered by comparing against e in one direction of the proof. In the converse direction, reflecting the second coordinate forces it to vanish at any fixed point. [The marks](SymIntrinsic.lean#L49) e and o are determined even if f changes.
2. [The full group action](SymAction.lean) either fixes every axial point or sends every axial point to its adjoint. By [the order theorem](SymOrder.lean#L43), whenever x moves to u and y moves to v, a single choice holds throughout the table. Either F(x,y) = F(u,v) everywhere, or F(x,y) = F(v,u) everywhere. One asymmetric pair detects which. [Composition](SymParity.lean) adds these choices modulo two. This classifies the order, and can leave many different symmetries with the same order.
3. Consequently the [orbit](SymFixed.lean#L61) of the entry F(x,y) consists exactly of that entry and F(y,x). In particular, F(x,y) is fixed exactly when F(x,y) = F(y,x). A cell satisfying F(F(x,y), F(y,x)) = o prints one of two distinct opposite phase labels. A symmetry exchanges them, so no predicate invariant under every symmetry can distinguish one from the other. When f also stays fixed, [the action on rows](SymFrame.lean#L100) is the identity or coordinatewise adjoint.
4. The definition of [Fixed](SymFixed.lean#L44) mentions no frame. Its points coincide with the self-adjoint scalars. [Drawn arithmetic](SymScalars.lean#L43) stays in this set, including subtraction and unique two-sided inversion away from zero. [Four readings](SymFixed.lean#L84) occur exactly for quadruples of fixed points. The [previous plane theorem](../work-intrinsic-rank/RankAsymmetry.lean#L43) identifies agreement of all four readings with equality of incidence rows, and gives the anisotropic norm. This is a coordinate theorem over the recovered fixed scalars. No analytic identification of these scalars with ℝ has been made.

[The combined statement for these four steps](SymIntrinsic.lean#L55) needs no general convergence clause.

## Replacing the unit law with zero tests

A [readout](../work-intrinsic-rank/RankInput.lean#L43) is a sample relation U seeded by a successful reverse-label comparison with the unit. Its data include a speed bound, printed values and an emitting process. The reproduction test has two clauses.

* For each readout there must exist an offset c and a column y with a [passing window](SymWindow.lean#L43). At each mark j there must be a point z within two allowed balls of the sample and a point a drawn as c + z with F(a,y) = o. Both witnesses may initially depend on j. Incidence in column y forces a to agree across marks, then cancellation forces z to agree. [The window lemma](SymWindow.lean) recovers survival through every prefix with the paired motions.
* If a row of F contains an o, restricting to [checked columns](SymInput.lean#L44) must leave at least one o in that row. A column qualifies when its axial comparisons match those of o, or when a readout at offset o has at least one passing window and satisfies a restriction. For each passing window, any axial point a hitting its zero must either agree with the candidate column on axial incidence or hit a zero in that column.

The second test allows both alternatives. [Separation](SymSeparate.lean) rules out a shared readout for two incident axial points x, y. Their squared separation has value (1 + N(x)) + (1 + N(y)), incompatible with meeting the same readout. Together with uniqueness on a column, this proves the sole surviving unit image required in the previous formulation. [Coverage then extends to every column](SymInput.lean#L96).

[Recovery](SymInput.lean#L101) proves an equivalence under local return. Thus these tests eliminate explicit survival and uniqueness predicates from the input, with the same logical strength jointly. The [input inventory](Inputs.md) has 118 entries, including 14 core declarations. The earlier formulation had 117. These counts measure dependencies of the formula. They do not count independent assumptions. Of the eleven local definitions, five enter the joint test. The rest express intermediate tests or conclusions.

## Limits and concrete examples

[The two counterexamples](SymWitness.lean) check the remaining conditions against actual tables. The twisted quadratic extension returns locally and has asymmetric entries. It has no readouts, so the window condition holds vacuously while row coverage fails. The untwisted extension has the two phases and excludes infinitesimals, yet a readout fails at every offset and column. The proof does not establish that the latter table passes row coverage.

[Existence of a passing table](SymEntry.lean) remains equivalent to existence of a closed whole function table. A full witness would imply the weak limited principle of omniscience for Boolean sequences. Neither existence nor an implication from the bare invariance principle has been established. In particular, the proof does not yet identify the unique analytic CH²/CP² pair or settle whether row coverage by itself gives a passing window for every readout.

## Checking the proofs

[The inventory](theorems.json) covers all 65 theorems and [the audit](symmetry-audit.json) covers all 76 mathematical declarations in the 19 local modules. No mathematical declarations were excluded. [SymReplay](SymReplay.lean) checks the four dependency sets in separate empty Lean 4.29.1 kernel environments at trust level zero.

| Replay | Submitted declarations | Theorems | Generated recursors |
| --- | ---: | ---: | ---: |
| Direct selection | 11,397 | 8,295 | 235 |
| Recovery | 3,044 | 2,271 | 56 |
| Two obstructions | 12,254 | 8,896 | 242 |
| Combined | 12,619 | 9,188 | 244 |

The original compilation path transitively loads [37 historical family-search modules](forbidden.txt). No declaration from any of them appears in these four dependency sets. No Mathlib or Drk module is loaded. The direct and recovery proofs also exclude the concrete field models. [Four historical controls](probes/Scope.log) still report propext, Classical.choice and Quot.sound. All local theorems have empty axiom lists.

The combined check proves membership for all 9,188 theorems in each of two scopes, including the recording rules themselves. One is the fixed incomplete table. The other is conditional on a whole realization. These are proofs of membership of the original statements with their hypotheses intact. They do not discharge those hypotheses. The [direct replay](proofs/Direct.log) checked 11,632 declarations. The [combined replay](proofs/Sym.log) checked 31,239 including 27,564 proofs after recording. Both standalone proof files contain no imports, axioms or quotient primitives. Their verification relies on Lean's underlying type theory and kernel.

The [standalone checker](proofs/Check.lean) compares the 104 project declarations in the input formula against [Datum.lean](proofs/Datum.lean), which uses only Init. The checker itself uses Lean's metaprogramming API. With a matching compiler, the proofs directory can be checked separately from the source tree. Set `SYMMETRY_LEAN_ROOT` if the toolchain lives elsewhere.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B probes/query.py SymmetryTest.select_symmetry --to SymmetryTest.fixed_arithmetic
python3 -B probes/query.py SymmetryTest.recover --to SymmetryTest.incident_distance
python3 -B probes/query.py SymmetryTest.from_rows --to SymmetryTest.radial_of_fixed
```

The second command also verifies the pinned predecessor, [the separate rank checkpoint](../work-intrinsic-rank/README.md), both clean build receipts, the theorem inventory and the input and proof dependency graphs. Add `--rebuild` to repeat the local build and standalone replay.
