# Selection from a table that can run again

[SymReturn.select_restart](ReturnSelection.lean#L95) takes a binary function F on an arbitrary type, three marks e, f, o and **one joint condition**. It gives the earlier conditional selection without a list of possible geometries. The graph K(x,y,z) means F(x,y) = z. It includes the output label.

## What the joint condition asks

[Restart](proofs/Datum.lean#L427) is the only new mathematical definition written in this stage. The [input index](Inputs.md) shows its dependencies alongside the earlier finite-centre criterion.

1. [Local return](proofs/Datum.lean#L375) supplies the frame, separation of orbits, a path equation and one calibration. These remain substantive conditions on K.
2. For every [paired motion](proofs/Datum.lean#L210) moving the unit e to v on its first leg, some [trace](proofs/Datum.lean#L417) has a persistent image of e at offset o. Every such image must equal v or be incident to v. The trace may depend on the motion. The test specifies neither a unique answer nor a choice of side.
3. Each trace at e recomputes a [response S](proofs/Datum.lean#L411). Somewhere on S a further trace must be possible. Both the new mark and the new trace are free. [Equivalently](ReturnSelection.lean#L56), some output of S occurs as an input of S, on either side.

The second clause concerns the orbit of the marked point. The third concerns the ability to continue on the response. Both use the relational incidence read from the graph. A trace includes an arbitrary state type, initial state, transition and emissions meeting the printing and speed conditions. There is no computability restriction.

## Why this selects

The identity motion is enough to start [the uniqueness argument](ReturnOrbit.lean#L103). Its report can meet the unit or its incident axial partner. If it met both, twice the unit would be smaller than every positive bound. [Scaling by the half-unit](ReturnApart.lean#L47) rules that out. Two incident answers must coincide by axial uniqueness. This pins one report and yields separation of intersections. The other motions then reach every nonzero axial point. Together these facts derive the earlier copying condition. The reverse implication holds as well.

[Continuation](ReturnSelection.lean#L47) forces every original comparison to return with its original label. The [equivalence](ReturnSelection.lean#L78) recovers the old finite-centre test in both directions. [Selection](ReturnSelection.lean#L95) gives the intrinsic chart with arithmetic, quadrance and spread, point logic, two phase values, a closed realized comparison on flags, and a total comparison-preserving correspondence between any two passing tables. For fixed points all such correspondences give the same partner.

[Iteration](ReturnIterate.lean#L54) preserves the table, chart and point logic at every natural-number stage even if the trace changes. [An infinite trajectory](ReturnIterate.lean#L84) is constructed by recursion from a passing input. Agreement means pointwise logical equivalence at every triple. The theorem does not assert equality of the functions in Lean or uniqueness of the underlying type.

## What symmetry and recording can establish

For local return and copying, write S for any readout response. The [symmetry test](ReturnInvariant.lean#L90) permits the output label to move along with the inputs. Equality of the sets of symmetries is equivalent to K(x,y,z) ↔ ¬¬S(x,y,z) at every entry. [One proposition](ReturnUpgrade.lean#L59) controls the passage to actual agreement. For R meaning “there exist x,y with S(x,y,y)”, agreement is equivalent to symmetry equality together with (¬¬R → R). No general elimination of double negation is used.

[The cubic example](ReturnSingleton.lean#L29) passes every finite cutoff of one trace. Only (origin, origin, unit) survives all cutoffs with persistent images. It records every proved proposition and reads both truth values. It also acquires an extra involution, admits no reuse of an output, lacks point logic and cannot start another trace. This is an example under local return and copying. It fails Restart.

## Scope

[Existence](ReturnSelection.lean#L124) of a passing table is equivalent to existence of a closed whole function table. Neither side has been proved here. Deriving all three requirements just from primitive symmetry reproduction and identifying the resulting structure analytically with CH²/CP² remain open. The earlier real and complex field examples for the weaker source condition do not decide this joint test.

## Verification

```sh
python3 -B check_entrypoint.py
python3 -B proofs/recheck.py
python3 -B probes/query.py SymReturn.select_restart --to SymReturn.edge_apart
python3 -B check_entrypoint.py --rebuild
```

The first command checks both clean builds and inherited inputs. The second requires only the proof directory and the pinned Lean 4.29.1 toolchain. The third traces the proof graph. The fourth rebuilds the local modules with warnings as errors and repeats the audit.

* [Inputs](Inputs.md) lists every declaration written in the [independent statement](proofs/Datum.lean#L460). Its sole import is the implicit Init. The [checker](proofs/Check.lean#L68) matches the exact kernel expression of the criterion and all 111 project declarations among its 125 dependencies against the exports. The statement supplies no proof.
* [Declarations](Declarations.md) covers 69 theorems and one written definition in 17 modules. Lean adds six helper definitions. The [inventory](probes/declarations.jsonl) lists the 13,140 submitted declarations in the combined proof graph with their types, owners and direct dependencies.
* The [selection export](proofs/Direct.log) checks 12,107 declarations including 8,698 proofs without a field model. The [combined export](proofs/Return.log) checks 32,532 declarations including 9,571 proofs and two sets of 9,571 membership proofs. One set concerns the previously constructed table, the other every whole realization conditional on its existence. [Membership verification](ReturnReplay.lean#L181) applies the recording rules to proofs after the kernel has checked them. All hypotheses remain in the recorded statements.
* Both exports start with an empty environment at trust level zero, with no imports, axioms or quotient primitives. The [audit](return-audit.json) checks actual declaration owners. Ordinary source elaboration transitively loads the [37 historical search modules](forbidden.txt). None supplies any declaration to these proofs. The unrelated [family_closed](../work-native-profile-comparison/NativeProfileSolution.lean#L14) is about predicates indexed by natural numbers. There is no four-family exhaustiveness premise.
* Neither Mathlib nor Drk is on the source import path. Four [historical controls](probes/Scope.log) use propext, Classical.choice and Quot.sound. The audited proofs use none of them. This is an axiom audit relative to Lean's logic and kernel.
