# One more test forces exact reproduction

[Repeat.select](RepeatSelection.lean#L79) proves a selection theorem on the original point type. Its [input](proofs/Datum.lean#L399) contains no point permutation, chosen point stream, scalar field, or list of possible geometries. The proof recovers the compact cubic, its unique signed partner up to comparison agreement, and a symmetry acting simultaneously on both inputs and the output.

The conclusion about motion is **relational**. Each point has an image and each point is reached. Choosing one image for every point in a single function on the original type is a separate issue.

## What must reproduce

Write \(K(x,y,z)\) for a comparison of \(x,y\) with result \(z\). Fix marks \(e,f,o\). Put \(K_0=K\), and at every stage take the intersection of the responses to all scripts based on the current incidence

\[
 K_{n+1}(x,y,z) \;\longleftrightarrow\;
 \forall U,\quad
 \mathrm{Script}(\mathrm{Links}(K_n),e,U)\ \Rightarrow\
 \mathrm{Redo}(K_n,e,U,x,y,z).
\]

This is [Common.Shared](proofs/Datum.lean#L383). A [script](proofs/Datum.lean#L362) prints expressions with a phase condition and a bound on the rate of approach. A [response](proofs/Datum.lean#L354) compares images of the two inputs that persist through all finite cutoffs. Throughout, \(A\equiv B\) means agreement at every triple, with no function or proposition extensionality required.

Three simultaneous preliminary tests remain on \(K\).

| Test | Required content |
| --- | --- |
| [Reports](RepeatInput.lean#L49) | Every point can be carried to an endpoint recognized by a report or to the origin. Aligned points must be reported in place. The expressions have a state evolution. Choosing a stream of their point values is unnecessary. |
| [Local edges](proofs/Datum.lean#L374) | Each incidence has an incident image exchanging the readings at the two marks under every linked motion. |
| [Orbit equation](proofs/Datum.lean#L327) | The jointly computed comparison, extended along the permitted changes of input, agrees with the table. |

These conditions [give local return](RepeatLocal.lean#L138). The [unit report](RepeatApart.lean#L90) determines one surviving image. Translating by a point in every positive ball would contradict that uniqueness, giving [separation](RepeatOffset.lean#L112). Neither a program emitting points nor their partners is needed for this step.

The last clause of [Law](RepeatLaw.lean#L53) asks for **one script at any mark on \(K_1\)**. It need not be a script from the first stage. It is a specific mathematical condition on what can be written again.

## Equivalent ways of completing the three tests

Under the preliminary tests, each line below is equivalent to \(K_1\equiv K\).

* [One incidence](RepeatNext.lean#L64) exists anywhere in \(K_1\).
* [One script](RepeatNext.lean#L81) is possible on \(K_1\) at \(e\). [Any mark](RepeatLaw.lean#L57) works for the existence test.
* [No comparison is gained](RepeatNext.lean#L102) on passing from \(K_1\) to \(K_2\). Equivalently \(K_1\equiv K_2\).
* [Every original script](RepeatNext.lean#L60) has a common intersection. The [point is unique](RepeatLaw.lean#L82), and each individual response reproduces \(K\).
* [Two simultaneous restrictions](RepeatLaw.lean#L66) hold. The full symmetry correspondences of \(K_1\) and \(K\) coincide, **and** \(K_2\equiv K_3\).

For the first implication, a single incidence requires a constant row in \(K_1\). This row supplies a comparison whose second input is the unit. It therefore cannot be supported only at the origin. The [response formula](RepeatResponse.lean#L100) forces the existence of every intersection.

## Why two returns matter

Let \(P\) mean \(K_1\equiv K\). For a triple \(v=(x,y,z)\), the proved formulas are

\[
\begin{aligned}
 K_1(v)&\longleftrightarrow K(v)\land ((x=o\land y=o)\lor P),\\
 K_2(v)&\longleftrightarrow (P\to K(v)),\\
 K_3(v)&\longleftrightarrow (\neg\neg P\to K_1(v)),\\
 K_4&\equiv K_2 .
\end{aligned}
\]

The [second formula](RepeatNext.lean#L93) follows because any test at the second stage implies \(P\). The [third](RepeatCycle.lean#L82) and [fourth](RepeatCycle.lean#L106) then follow using stability of the original comparisons. The assertions concern the given return operation. They do not assert that there is a proper two-cycle.

| Test | Exact logical content |
| --- | --- |
| [Equality of all symmetry correspondences](RepeatCycle.lean#L64) | \(K_2\equiv K\), equivalent to \(\neg\neg P\) |
| [Agreement of the second and third returns](RepeatCycle.lean#L91) | \(\neg\neg P\to P\) |
| [Both together](RepeatCycle.lean#L122) | \(P\) |

The [countable example](RepeatEntry.lean#L29) passes the preliminary tests and every finite cutoff of every script. Its first return has only \((o,o,e)\) and has an extra symmetry. No script can be written anywhere on that return. The second and third returns contain every triple by vacuity. This example rules out relying on finite success, mere nonemptiness or \(K_2\equiv K_3\) alone.

## Geometry, motion and readback

[The two signs](RepeatSigns.lean#L70) are determined on \(X\). The compact sign satisfies whole comparison and has no pole. The opposite sign has a pole, so it fails whole comparison. The [underlying formulas](../work-intrinsic-centre/CentreHermitian.lean#L52) give the cube of \(1+\langle x,y\rangle\) and the reciprocal cube associated to \(1-\langle x,y\rangle\), with a specified zero value at the pole.

[The coordinate theorem](RepeatSigns.lean#L84) fixes the scale. Two perpendicular directions occur and three mutually perpendicular directions are impossible. There are two conjugate choices of phase. Four self-adjoint readings recover a point up to equality of incidence rows. The [intrinsic chart](../work-native-intrinsic-bits/NativeIntrinsicBitsEntry.lean#L27) supplies [quadrance, spread and arithmetic](../work-native-orbit-return/NativeOrbitReturnDirect.lean#L16), inverse relations and point logic. The input still uses projective expressions defined by incidence.

[The mirror](RepeatAction.lean#L102) moves a distinguishable pair and acts on every table agreeing with \(K\), including the successive returns. A [correspondence fixing the second mark](RepeatAction.lean#L84) either preserves each row or acts by the adjoint on both coordinates. These algebraic facts follow already at the preliminary stage. The fourth condition ensures exact reproduction and [iteration](RepeatSelection.lean#L63). The reproduced table [records the rule](RepeatSelection.lean#L52) that licenses another step.

For the stronger functional conclusion there are two separate comparisons.

1. [Repeat.reproduced](RepeatBridge.lean#L69) keeps the previous point streams. It suffices to require the moving permutation entirely on \(K_1\). Its preservation of \(K\) follows.
2. [Repeat.full_of_rows](RepeatBridge.lean#L94) derives the old point streams and permutation from Law with a decoder for realized incidence rows. [Repeat.read_iff](RepeatRows.lean#L63) gives the exact cost of this decoder under local return. Equality on \(X\) must be stable under double negation, and each uniquely satisfied predicate on \(X\) must admit uniform extraction of its witness. This supplies the [mirror](RepeatRows.lean#L93) and [point emissions](RepeatLive.lean#L54). The [unmarked equivalence](RepeatBridge.lean#L111) retains both requirements on the full closure side. It does not claim that either is necessary for every presentation of a closed table.

## What is still open

The three preliminary conditions and the ability to write another script still require justification from the primitive datum. The formal term “script” has more content than the bare ability to state a proposition. A witness to Law [implies WLPO](RepeatDecision.lean#L190). For each Boolean stream either all entries are false or it is impossible that all are false. The proof prints progressively smaller reciprocal values, freezing the value at the first true bit. It uses a sample when needed and the recovered unique limit.

Unconditional existence of such a table, full closure on the original points without an extra representation hypothesis, and equivalence with the standard analytic CH² and CP² are open. The proof makes no claim of a unique literal point set or unique fixed point among arbitrary unconstrained tables.

## Kernel audit

* The [input inventory](Inputs.md) traces 97 project declarations on the input side and 102 in the entire [standalone criterion](proofs/Datum.lean#L407). Its 116 dependencies include 14 from Lean. No theorem is embedded in the formula. [The checker](proofs/Check.lean#L68) compares its type and transitive project definitions with the proof export.
* The [declaration guide](Declarations.md) covers 77 theorems and five written definitions in 17 modules. One additional pattern matcher was generated. The [dependency inventory](probes/declarations.jsonl) includes all 13,134 underlying declarations and their types. The [machine-readable results](foundation-progress.json) separate selection, the criterion, the failed example and all proofs.
* Two clean builds produced matching proof archives and audit reports. The [direct export](proofs/Direct.log) has 3,712 proofs. It has no model, point evaluator, earlier moving-input condition, or row decoder. Internally the argument uses the constructed mirror on flags and a constant point stream. The ordinary source import path contains [37 historical classification modules](forbidden.txt) and [four controls using standard axioms](probes/Scope.log). No classification declaration, Mathlib declaration or axiom enters the exported proof closures.
* The [combined export](proofs/Repeat.log) includes 9,563 underlying proofs, a recording of each in the constructed table and a recording of each in every full realization. Both exports replay at trust level zero starting with an empty environment. The [additional check](proofs/Check.lean#L108) derives the rule \(P\to(\mathrm{Law}(K,e,f,o)\to\mathrm{VerifiedBit}(K,P))\) and checks its application to every replayed theorem and to itself. This gives 3,713 and 28,690 checks respectively. The rule requires a proof of \(P\). The kernel and Lean type theory remain the foundation.
* [Negative tests](proofs/negative.py) substitute the original table for the returned table in the final test, exchange the inputs to the common response, and alter the in-place report. The checker rejects each at the changed definition. The standalone replay and negative tests also ran in a temporary directory containing only the proof bundle.

Run the following from this directory. The standalone scripts require only the contents of `proofs/` and Lean 4.29.1. Set `REPEAT_LEAN_ROOT` to the toolchain root if it is installed elsewhere. The last command repeats the clean build in this separate project.

```sh
python3 -B check_entrypoint.py
python3 -B proofs/recheck.py
python3 -B proofs/negative.py
python3 -B probes/query.py Repeat.select --to Repeat.pin_unit
python3 -B probes/query.py Repeat.combined --to Repeat.stability_iff
python3 -B probes/query.py Repeat.obstruction --to Repeat.frozen_zero
python3 -B check_entrypoint.py --rebuild
```
