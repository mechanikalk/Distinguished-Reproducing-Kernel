# Recovering the two kernels from one table

[Selection](ReturnShiftSelection.lean#L57) · [Exact return](ReturnShiftDual.lean#L71) · [Competing evaluations](ReturnShiftModels.lean#L78) · [Proof inventory](shift-inventory.md) · [Expanded construction](shift-inputs.md)

## What is selected

At a fixed admissible incidence geometry and unit, the joint tests select a unique ordered pair of kernels. From the compact member alone a single rule \(S\) now constructs the other member. The same rule reverses the construction. In the project's notation for the recovered pairing \(h\), the signed kernels are

\[
 K_+(x,y)=(1+h(x,y))^3,\qquad K_-(x,y)=\frac{1}{(1-h(x,y))^3}.
\]

The formula for \(K_-\) is for regular cells. The project stores zero at a pole in the extended algebraic table. The proof covers these cells. The equations are pointwise equivalences of ternary relations including their output labels.

The [unmarked statement](ReturnShiftUnmarked.lean#L41) reads

\[
 (\exists e,f,o\;\mathrm{Partners}(K,L,e,f,o))\quad\Longleftrightarrow\quad
 \mathrm{WholeComparison}(K)\ \land\ L\simeq S(K).
\]

On these inputs \(S(K)\simeq L\), \(S(L)\simeq K\), and \(K\not\simeq L\). Thus \(S\) has period two here. One step changes some values. Two steps reproduce every old value. The [symmetry theorem](ReturnShiftSymmetry.lean#L74) proves that a covering relation between two compact tables carries their entire ternary relations exactly when it does so between their partners. In particular the two members of each pair have exactly the same symmetries. [Addition and the constant row](ReturnShiftCycle.lean#L68) also agree.

## How the rule works

Write \(Q\) for the links of a table. A directed edge is a cell whose output indexes a constant row. Links allow either direction. The definition of [the operation](ReturnShiftTest.lean#L38) takes only the table.

1. Translate probes by the other input using the intrinsic sum of \(Q\). This sum ranges over total ternary relations that respect the origin and agree on all nonzero directional tests. It is defined from incidence.
2. A proposed shifted row must keep all old contacts under that translation. On a compact returning table, whenever a contact exists, [two distinct translated contacts suffice](ReturnShiftSparse.lean#L55). When there are no contacts the condition is vacuous.
3. Apply the test in both inputs. Keep a probe of the result if it is attainable in both readings. The provisional output labels need not be identified.
4. Select an already emitted label whose entire row is exactly this set of probes.

The construction takes no chosen sign, marked point, second table, exponent, product, inverse or pole convention as an input. The [forward proof](ReturnShiftOutput.lean#L66) and [reverse proof](ReturnShiftDual.lean#L60) use the established geometry of a returning table. In coordinates the regular forward change is \(a=x/(1-h(x,y))\), which makes \(1+h(a,y)=1/(1-h(x,y))\) in the convention linear in the first argument. The relational proof does not divide at a pole.

The [product test and inverse law](ReturnShiftPair.lean#L58) from the preceding package follow for this constructed pair. The [selection result](ReturnShiftSelection.lean#L57) tests the two exponents independently at a regular interior cell. Each must equal three. The [geometric existence and uniqueness theorem](ReturnShiftSelection.lean#L77) starts from `dg_base Q e o`, equivalent in the previous work to a `Start` geometry with some auxiliary mark. Every eligible pair at the same incidence and unit has the same origin and both of the same tables, even if the auxiliary mark differs.

## Which condition is doing the selection?

`WholeComparison` compares the input table with the independently generated full replies on every test of intersection and inclusion. This is a substantive condition. The [single diagonal criterion](ReturnShiftOnce.lean#L49) provides another formulation at a frame. It needs the probe frame, separation on the specified orbit, and the global path equation using the table's own unit diagonal as stopping predicate. Given those conditions, it suffices that **every** label at \((e,e)\) survives the independent joint reading. The [joint theorem](ReturnShiftSelection.lean#L43) combines this with the partner construction.

A [mixed quadratic and cubic table](ReturnShiftOnce.lean#L145) keeps the original links, label-preserving transports, path equation and a shared diagonal answer. It fails whole comparison. This explains the universal quantifier in the diagonal test. The example has multiple labels at one cell.

### A single-valued counterexample with the full metric

Take a genuine pair. On each side replace every nonzero output by the unit and keep zero unchanged. Call the resulting tables \(A,B\). Lean proves all of the following together.

* [Each cell has exactly one answer](ReturnShiftCounter.lean#L49). The two tables retain the respective original incidences, the constant row and its unit. [They are distinct, share all their own symmetries, and alternate](ReturnShiftCounter.lean#L88) under the very same rule \(S\).
* [Every quadrance and spread reading agrees](ReturnShiftMetric.lean#L67) with the original compact metric on both sides. These are the project's recovered compact measurements on either sign.
* [The disagreement at the unit](ReturnShiftRun.lean#L41) is unavoidable. The original value there differs from both zero and the unit. In the scalar normalization it is \(2^3=8\). The replacement gives \(1\).
* [A closed example](ReturnShiftModels.lean#L78) constructs the evaluations for every finite depth. All equal-argument spread readings give exactly the unit, the complete measurements persist and every stage fails whole comparison. The [underlying example](ReturnShiftModels.lean#L44) has an enumerable point set and the original incidence satisfies the stronger return sentence.

This example tests iteration of \(S\). The older full replies are a different operation. The theorem does not say that a compressed table passes the full reply conditions, or that it preserves every original output label. Keeping the metric through these shifts and reproducing all the original values are mathematically distinguishable requirements.

## Scope

The row rule is a construction. No claim is made that a bare invariance principle forces this choice of update. On whole comparisons, a consistent measured unit over all finite chains of full replies is proved, and the resulting pair is unique for the given geometry and unit. There is no classification by four candidate families. The two-coordinate geometry is present in the underlying tests. The argument does not independently force the analytic complex field, completeness, a unique ambient space, or a physical length scale.

The [endpoint example](ReturnShiftModels.lean#L66) has genuine whole comparison, a consistent measured unit, the constructed partner and fresh finite refinements. A required bound at the unit has no representative. Even with the stronger return sentence, the [enumerable example](ReturnShiftModels.lean#L44) remains. These distinguish the kernel result from uniqueness of the analytic complex spaces.

## Verification

The [inventory](shift-inventory.md) lists 84 theorems and four definitions in 26 Lean modules. Three definitions describe the row operation. The fourth is the binary counterexample. The [input expansion](shift-inputs.md) lists all 25 dependencies including the operation itself. Ten are project definitions, with the specification and constructor of `ProbeSum` and the underlying logic accounting for the rest.

The [recording theorem](ReturnShiftSelection.lean#L92) puts the selection, return, common symmetries, consistent unit, chart and point logic into the existing record at arbitrary finite depth. The dependency audit also checks membership for each submitted proof. Recording a proved conditional proposition retains its hypotheses.

Two runs with Lean 4.29.1 on the same installation, one in a fresh directory of the package sources, produced byte-identical [combined inputs](shift-input.txt), [replay logs](shift-replay.log) and [audits](shift-audit.json). All 88 axiom lists are empty. Each replay checked 8,128 submitted declarations including 6,147 proofs and another 102 generated recursors, for 8,230 declarations at trust level zero in an initially empty kernel environment. Each rejected a corrupted proof.

The checked proof dependencies exclude Mathlib, quotient primitives, opaque declarations, placeholders, propositional extensionality, classical choice and quotient soundness. The abstract results use 4,728 declarations and exclude the field model examples. Lean's type theory and kernel remain the foundation. The proof that the row rule recovers the two kernels uses the prior projective geometry. The rule's short list of inputs does not measure the length of that proof.

The historical [statement ledger](shift-history.json) remains at 4,908 of 7,343, with 2,435 outstanding. These new theorems expand the intrinsic development. They have not been counted as replacements for historical propositions.

To check the package and pinned predecessor archives offline, run

```sh
python3 -B check_shift.py
```

To repeat the Lean kernel replay using the local Lean installation and compiled parent modules in [lean_path.txt](lean_path.txt), run

```sh
ulimit -s 65520
python3 -B replay_shift.py
```

The offline integrity check and the kernel replay are separate. The latter uses the local compiled dependencies to elaborate the combined input before resubmitting the proof dependencies to the fresh kernel.
