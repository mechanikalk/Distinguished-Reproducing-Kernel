# Selection from the symmetries of a comparison table

[EdgeTest.select](EdgeSelection.lean#L50) derives the compact cubic on a ternary relation and constructs its signed pair on flags. It applies to an arbitrary type with three marked points satisfying [four simultaneous conditions](proofs/Datum.lean#L460). The proof neither ranges over a list of geometries nor requires an exhaustiveness theorem.

The central result is that **one detectable action on each response forces exact reproduction of every comparison** under the other three conditions. The action can initially vary with the response. A [single action with the same witness](EdgeIterate.lean#L58) works for the entire collection once reproduction has been proved.

## How to read the datum

Write \(K(x,a,b)\) when comparing \(x\) with \(a\) gives \(b\). Its [incidence](proofs/Datum.lean#L237) comes from entries with a constant row as output, in either order. There are two different actions on this data.

* [Transport](proofs/Datum.lean#L102) moves both inputs together while the output label stays fixed.
* [Corresponds](proofs/Datum.lean#L428) moves all three entries together. Each point has an image and a preimage. The action is a relation, so no choice of a function on the entire space is needed.

For a response \(S\), [VisibleMotion](EdgeVisible.lean#L50) asks for a correspondence \(D\) of \(S\) with itself and one observed change

\[
D(x,y)\quad\land\quad S(x,a,b)\quad\land\quad \neg S(y,a,b).
\]

Thus the action preserves the table when all three places move together. Moving just the first input can be detected. This test refers only to the response. It specifies neither an axis, a target value nor a symmetry group in advance.

| Simultaneous requirement | Content |
| --- | --- |
| [Reports](EdgeReport.lean#L65) | A label-preserving action moves each point to a reported point. An aligned point must be reported in place. A [report](EdgeReport.lean#L50) uses one stream of radial points whose images can be supplied under every whole-table correspondence. |
| [LocalEdges](EdgeInput.lean#L54) | For each incident pair there is an incident pair with the two marked readings interchanged under every linked motion. The images can initially be chosen separately for each pair. |
| [OrbitEquation](proofs/Datum.lean#L359) | The original table agrees at all triples with the joint reading after the allowed variations of the two inputs. Its [track](proofs/Datum.lean#L293) and [stopping condition](proofs/Datum.lean#L338) are substantive geometric restrictions. |
| [Visible motion of each response](proofs/Datum.lean#L460) | For every [script](proofs/Datum.lean#L418) the [response](proofs/Datum.lean#L386) has a detectable action in the sense above. A script is a graph of values of printed expressions, subject to a phase condition and a bound on the rate of approach. |

The [input inventory](Inputs.md) follows these requirements down to the underlying definitions. It includes projective arithmetic defined through incidence, a language of expressions and tests on sequences. None of the four requirements has been derived here from bare invariance of a relation.

## How the constraints work together

1. **Recover the exchange.** Reporting gives coverage at the first mark. [Transfer of coverage](EdgeAlign.lean#L50) and the joint reading force the local images chosen for a shared endpoint to have the [same incidence row](EdgePatches.lean#L77). This yields a global correspondence. [Testing its image of the first mark](EdgeExchange.lean#L60) against every row forces the exchange of the marks. The [square of the exchange](EdgeDatum.lean#L84) is exactly equality of incidence rows. [Two exchanges](EdgeDatum.lean#L104) give actual point equality on the aligned axis and double-negated equality in general.
2. **Recover the partner stream.** On the axis a whole-table correspondence [fixes every point or acts by the adjoint](EdgeAxis.lean#L81). The choice holds for the entire axis. [Applying the mirror](EdgeReturn.lean#L60) to the single stream gives the paired stream. The [equivalence before imposing the fourth condition](EdgeReturn.lean#L81) isolates this step.
3. **Recover every cell.** In the visible change, if \(x\) is the origin, \(y\) cannot be the origin too. Moving all three entries then supplies a comparison with a nonzero first input. If \(x\) is already nonzero, the original entry suffices. [Either case](EdgeVisible.lean#L76) gives a common intersection for the script. With the first three tests this yields the [full solution](EdgeVisible.lean#L89). Conversely the [mirror exchanges the two phases](EdgeVisible.lean#L61) of each script, and absence of self-incidence makes that change detectable.
4. **Return the rules.** The [criterion](EdgeDatum.lean#L62) gives exact agreement at every triple. The [same conditions hold after each return](EdgeIterate.lean#L69), including runs where the script changes. The solution [records the proved recovery rules](EdgeIterate.lean#L110). The earlier [reusable-output criterion](EdgeDatum.lean#L67) is equivalent. Neither it nor its proof is needed to prove the new criterion or selection.

## What is selected

The result identifies \(K\) with the [compact cubic](../work-native-projective-closure/NativeSeedCube.lean#L17) and supplies the [intrinsic chart and point logic](../work-native-intrinsic-bits/NativeIntrinsicBitsEntry.lean#L16). On [flags](proofs/Datum.lean#L213) both signs give closed tables with the same incidence. The compact sign alone has whole comparison, and the other sign has a pole. Addition, multiplication, quadrance and spread agree with their constructions from crossings. Any two passing tables admit a correspondence preserving both inputs and the output.

The [test for closure on the original carrier](EdgeSelection.lean#L99) also asks for a nonidentity incidence relabeling fixing the two frame marks. Equality of rows and a correspondence between carriers leave a separate question about literal equality and bijections. Identification with the standard analytic CH² and CP² is open.

## A limit that loses its motion

[Euclid.failed_edges](EdgeEntry.lean#L28) gives a countable cubic table satisfying the first three requirements. On one script every finite cutoff returns the whole table and has a visible motion. In the limit exactly one entry remains, \((o,o,e)\). The limit still verifies every proved proposition. It has no incidence and no visible motion. No choice of marks makes the example pass all four tests.

[Existence](EdgeSelection.lean#L106) is equivalent to existence of a closed whole table. An unconditional witness remains open. [Every witness implies WLPO](EdgeSelection.lean#L113), the assertion that for every Boolean sequence either all entries are false or it is impossible that all entries are false. A nonempty response and the ability to record proofs are insufficient to obtain the fourth condition.

## What was checked

The [standalone statement](proofs/Datum.lean#L468) has only Lean's implicit Init import. The [proof checker](proofs/Check.lean#L68) compares the statement and all 117 project declarations among its 131 dependencies with the actual proof data. [Three negative tests](proofs/negative.py) change one clause at a time in VisibleMotion, LocalEdges and Movable. Each change must be rejected at the corresponding definition.

The [declaration index](Declarations.md) lists 56 named theorems and seven written definitions across 14 modules. Lean generated one additional pattern-matching definition. The [dependency inventory](probes/declarations.jsonl) contains 13,146 declarations with their types, owners and immediate dependencies. It includes the earlier constructions used here. The [machine-readable report](foundation-progress.json) gives the precise counts for each replay.

* The [selection proof](proofs/Direct.log) replays 11,672 declarations including 8,380 proofs without a supplied field, a table evaluator, the old output-reuse theorem or a four-family classification. The [37 excluded modules](forbidden.txt) occur on the inherited source import path. They contribute no declarations to either proof export.
* The ordinary collection lemmas about [unions of tables](../work-native-role-return/NativeRoleFamily.lean#L49), [comparison times](../work-native-complete-sweep/NativeCompleteFamily.lean#L28), [incidence](../work-native-complete-sweep/NativeCompleteFamilyEdges.lean#L56) and [successive depths](../work-native-profile-comparison/NativeProfileSolution.lean#L14) do occur. The [Cayley identities](../work-native-axial-selection/NativeAxialSelectionCayley.lean#L27) concern commutation of products.
* The [combined replay](proofs/Edge.log) checks 32,519 declarations including the counterexample. Every one of its 9,561 dependency theorems also has a checked verification in the constructed table and another in every full realization. These are proofs of membership **for propositions already proved**, including implications with their hypotheses intact.
* The [source controls](probes/Scope.log) expose historical results using Lean's standard axioms. Neither export includes those axioms. Both replay from an empty environment at trust level zero with no imported modules. Lean's type theory and the kernel implementation remain the checking foundation.

## Reproducing the checks

From this directory run any of the following commands.

```sh
python3 -B check_entrypoint.py
python3 -B proofs/recheck.py
python3 -B proofs/negative.py
python3 -B probes/query.py EdgeTest.select --to EdgeTest.motion_hit
python3 -B probes/query.py EdgeTest.criterion --to EdgeTest.mark_exchange
python3 -B check_entrypoint.py --rebuild
```

The first command checks two independent builds and the inherited compiler inputs. The builds produced byte-identical compressed proof exports and audit reports. The second uses only the files in `proofs/` and the pinned Lean 4.29.1 installation. Set `EDGE_LEAN_ROOT` to an alternative location for that same installation. The final command repeats compilation and kernel replay. Only the separate directory for this development receives build outputs.
