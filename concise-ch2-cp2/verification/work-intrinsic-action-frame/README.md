# Selection from a relation

[The selection theorem](ActionSelection.lean#L57) starts with an arbitrary ternary relation K on a type X, three marks e, f, o, and [Active](proofs/Datum.lean#L445). It derives a unique output for every input pair. The proof uses no list of candidate geometries, scalar field, dimension, choice of evaluator or copying law.

## What still goes in

K(x,y,z) records that x and y compare to z. [Incidence](proofs/Datum.lean#L239) between x and y means that in one of the two orders they have an output whose row is constant. Thus even a single incidence carries information about a whole row.

The four requirements on the same table and marks are as follows.

1. [Focus](ActionInput.lean#L57) requires a probe symmetry taking each x to a reported v. If x is already aligned with e, it must be reported in place. A [report](ActionInput.lean#L50) uses a trace and at least one incident pair (a,b). The point a persists as an image of e through every cutoff. The point b is a paired image of e. Every pair passing these tests must include v as an endpoint, with o exempt from that last requirement. Neither side nor uniqueness is specified.
2. [RawSwap](proofs/Datum.lean#L271) requires a probe symmetry interchanging e and f.
3. [OrbitEquation](proofs/Datum.lean#L369) requires the table to agree with the joint reading after allowing the indicated changes of inputs. The [reading rule](proofs/Datum.lean#L352) uses paired motions, a scan and incidence paths. This is a substantial reproduction requirement.
4. Each [trace](proofs/Datum.lean#L402) must leave one incidence in the [persistent response](proofs/Datum.lean#L396). Its location is free. The trace uses an arbitrary state type, step and emissions meeting the printing and speed rules.

[The exact equivalence](ActionCriterion.lean#L68) identifies these requirements with ReturnsAt and the paired meeting condition. The [input index](Inputs.md) traces their complete definitions. The new test is equivalent to [Restart on function graphs](ActionGraph.lean#L50). This establishes a change of premises and a generalization to relations. It makes no claim of a strict logical weakening on functions.

## How the geometry returns

* One trace yields an incident pair and an origin. [The reports](ActionInput.lean#L81) identify that origin with o. The very same reports supply coverage of the axis and orientation into it.
* Suppose two points on the axis give identical incidence rows. The path equation lets us [change a representative](ActionAlias.lean) in a persistent image. Replace either endpoint of the reported pair, or both if needed. [The endpoint condition](ActionRows.lean#L52) forces the replacement to equal the original point. The origin case uses its empty incidence row. This derives [orbit separation](ActionRows.lean#L98) before constructing the chart.
* The reports and the unit–partner distance calculation now give [uniqueness of meetings](ActionMeeting.lean). The surviving incidence supplies a meeting for each trace. [Restoration](ActionRestored.lean) gives exactly the original labeled comparisons and permits the same trace to start again. [Iteration](ActionFold.lean#L83) re-establishes Active on every response. Each stage records its own condition and the general rule for the next step.
* [The output law](ActionLabels.lean) gives a unique axial label in each cell. Exactly two labels return to the origin when compared with the reverse label. Both are attained. Each gives four scalar readings, determined up to equality of incidence rows, and the unit-weight norm law. The chart includes arithmetic, quadrance, spread and point logic. The pullback to flags realizes the compact kernel.
* [Uniqueness](ActionSelection.lean#L46) holds for the labeled relation at fixed incidence and unit, even across different choices of the other marks. Active on a given relation determines the unit and origin. There is no general claim that the third mark or an arbitrary relabeling is unique.

## Where selection of values still matters

The pointwise conclusion has the form “for every x,y there exists exactly one z”. Extracting a function of x and y from a proposition would require further justification. [Branches](ActionWords.lean#L49) asks only for a single tree for each starting point and three fixed right inputs. Each finite word specifies a succession of comparisons. The letters 0 and 1 choose the first and second input. All other indices choose the third.

[Finite trees](ActionFinite.lean) exist to every requested depth. [Overlap](ActionDepth.lean) proves agreement on every word tested by both trees. Branches is therefore equivalent to supplying the finite trees simultaneously as one sequence for each seed and triple. The proof does not extract this sequence from separate proofs at every depth.

[Closure](ActionClosure.lean#L84) uses one tree on flags at the three interval probes, supplied by two original trees for the point and its partner. This gives a full basis and a closed whole comparison on flags. [Comparison](ActionClosure.lean#L99) relates any two passing tables with Branches by a total correspondence in both directions preserving all three slots. If an evaluator is already supplied, Branches follows by folding each finite word. The [conditional existence theorem](ActionGraph.lean#L63) for functions still applies.

## Counterexample and limits

[The countable cubic model](ActionEntry.lean#L29) satisfies the first three requirements and Branches. One trace passes every finite cutoff. Its persistent response verifies every proved proposition but contains no incidence. No change of marks can make the model active. In particular, even evaluating the entire table does not imply the fourth requirement.

[Active implies WLPO](ActionSelection.lean#L87). For each Boolean stream, either every entry is false or it is impossible for every entry to be false. This is a consequence with a hypothesis. Existence of an active table, deriving the joint conditions from primitive symmetry alone, all-depth assembly for arbitrary relations and analytic identification with CH²/CP² remain open.

## Verification

```sh
python3 -B check_entrypoint.py
python3 -B proofs/recheck.py
python3 -B probes/query.py ActionFrame.criterion --to ActionFrame.left_row
python3 -B probes/query.py ActionFrame.closure --to ActionFrame.flag_branches
python3 -B check_entrypoint.py --rebuild
```

The first command checks the sealed builds and inherited files. The second runs the standalone proofs using just the proof directory and the pinned Lean 4.29.1 toolchain. The queries trace individual dependencies. The last command repeats the local build and audit.

* [The equivalence](proofs/Datum.lean#L453) is restated independently with only the implicit Init import. [The checker](proofs/Check.lean#L68) compares its kernel expression and every one of the 113 project declarations among its 127 dependencies. The statement contributes no proof.
* [The index](Declarations.md) covers 59 theorems and four written definitions in 18 mathematical modules. Lean adds three generated helpers. [The proof graph](probes/declarations.jsonl) contains the types, owners and direct dependencies of 13,225 submitted declarations.
* [The direct proof](proofs/Direct.log) replays 11,271 declarations including 8,041 proofs. The selection and equivalence use no function graph, copying, field model or tree evaluator. [The combined export](proofs/Action.log) replays 32,754 declarations. Its 28,917 proofs consist of 9,639 original proofs and two sets of 9,639 membership proofs. These concern the constructed table and, conditionally, every whole realization. The [recording step](ActionReplay.lean#L181) uses proofs checked beforehand and preserves their hypotheses.
* Replay starts from empty Lean kernel environments with no imports, no axiom declarations, no quotient primitives and trust level zero. [The audit](action-audit.json) checks proof dependencies by source module. Ordinary elaboration transitively loads the [37 historical search modules](forbidden.txt). None contributes a declaration to these proofs. The source imports neither Mathlib nor Drk. Four [historical controls](probes/Scope.log) still use propext, Classical.choice and Quot.sound.
* The claim concerns these proof terms relative to Lean's logic and kernel. Recording a conditional result leaves the conditions to be supplied.
