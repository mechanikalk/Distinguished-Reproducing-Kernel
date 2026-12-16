# Recovering the update from incidence and a common unit

[The main theorem](ReturnReflexSigned.lean#L89) starts with a binary incidence Q, a reference point e and an origin o. Under the conditions below there exists a response family. Every response family satisfying the rules has the same output rows. Every accepted pair of tables agrees entry by entry with the compact and reciprocal cubics. [Each entry has a unique reading](ReturnReflexSigned.lean#L102).

## What the input says

Write \((x,y)\sim(u,v)\) when all elementary comparison tests transfer between the two ordered pairs. The [input inventory](reflex-inputs.md) spells out these tests. A change in the first slot is allowed when it preserves the projection readings along every line silent at the other slot. The same rule applies to the second slot. The diagonal has a single value.

The [marked law](ReturnReflexGauge.lean#L47) retains the ambient incidence requirements of the earlier construction. These include symmetry, row separation, an origin, the specified parallel shift, turns reaching the reference line, the contact or silence alternative and access to the live reference line by paired motions. The new requirement concerns **one** pair \((e,b)\).

* If \(z\) is on the reference line and \((z,b)\sim(e,b)\), then \(z=e\).
* For every ordered pair \((x,y)\), there is a dilation \(D\) with \((x,y)\sim(De,Db)\).

A dilation moves points on their own lines and respects agreement of projections. The same dilation acts on both reference points. It can vary between observations. The definition does not name a field, an exponent, an update or either table.

[The forward proof](ReturnReflexGauge.lean#L50) forces the silent points into one direction, supplies the second axis and recovers the earlier scalar construction. The calibration gives commutative multiplication. Applied to images of the reference pair, the common-scale condition gives one dilation valid on the whole table for each allowed change. [The converse](ReturnReflexEquivalence.lean#L43) works for every calibrated pair. The law is [equivalent to the preceding return test](ReturnReflexEquivalence.lean#L65).

## Why there is only one response

Take any total relation \(A_{x,y}\) on point names. Write \(u=A_{x,y}w\) as shorthand, allowing several names for an output. The [conditions](ReturnReflexContact.lean#L46) require the following.

1. For fixed \(w,y\), varying \(x\) preserves agreement on each live projection. Setting \(x\) to the empty row returns the original row \(w\). This is the [projection condition](ReturnReflexOffset.lean#L40).
2. Given \(u=A_{x,y}w\) and \(v=A_{y,x}k\), incidence \(Q(w,v)\) implies \(Q(u,k)\). Swapping the pairs proves the converse. Only ordinary incidence is tested.
3. When \(Q(x,y)\) holds, every pair after \(A_{x,y}\) is indistinguishable from the diagonal.

These conditions concern the response being characterized. Its existence is [proved from the input](ReturnReflexSigned.lean#L58). No response is supplied as a premise of the main theorem.

The [first step](ReturnReflexOffset.lean#L57) forces the form \(w+a(w,y)x\). When all image pairs are indistinguishable from the diagonal, [comparing with stationary probes](ReturnReflexContact.lean#L61) forces the image of x itself to be the empty row. This fixes the response on a contact. At any live w, [a single contact](ReturnReflexWitness.lean#L63) can distinguish the correct coefficient from every other coefficient. Swapping the pairs transfers its reading to w. The result is
\[
  A_{x,y}w=w+h(w,y)x.
\]

Here h is the recovered pairing. [The proof](ReturnReflexForce.lean#L44) includes empty inputs. The full adjoint identity on scaled probes follows. [The original incidence is recovered](ReturnReflexSigned.lean#L52) exactly where every image comparison is diagonal.

## Reading the response in the same units

To [reproduce](ReturnReflexRead.lean#L43) the simultaneous change M at a point w, find a point z with
\[
       (z,k)\sim(Mw,Mk)\quad\text{for every probe }k.
\]
This keeps the comparison probe stationary on the left. On the recovered plane, this relation is exactly scaling w by the effect of M on oriented areas. The [effect of the response](ReturnReflexFactor.lean#L61) is \(t=1+h(x,y)\).

Apply the same observation rule twice.

* [Return the displaced point](ReturnReflexAction.lean#L43) in those units. The result is \(B_{x,y}w=tA_{x,y}w\).
* Read that joint change at the reference e. Its scale is \(t^2\) from the two commonly rescaled inputs and \(t\) from A.

For the opposite reading, take the displacement that [undoes the first on a common contact](ReturnReflexCycle.lean#L43). This gives the negative of x. Then [solve the reproduction equation backwards](ReturnReflexReverse.lean#L44) for the input giving the unit. The two readings are

\[
 K_+(x,y)=(1+h(x,y))^3,\qquad
 K_-(x,y)=\operatorname{inv}_0\!\big((1-h(x,y))^3\big).
\]

The reciprocal is genuine at every nonzero value. The collapsed case has the explicitly assigned empty reading. The [degree test](ReturnReflexDegree.lean#L44) works at every nonzero diagonal point with its opposite. It varies the two natural exponents independently and forces \((3,3)\).

[Either incidence](ReturnReflexSolution.lean#L48) may supply the starting relation, including repeated names for rows. [Readback](ReturnReflexSolution.lean#L100) recovers both tables from each side, the same unit and agreement of quadrance and spread. [Finite recording](ReturnReflexRecord.lean#L44) includes the recovery rules and the characterization of the tables at any two finite depths.

## How much freedom remains?

On the recovered plane the comparison itself satisfies a [uniqueness theorem](ReturnReflexComparison.lean#L82). Take any equivalence on ordered pairs that respects the elementary changes, all [specified probe replacements](ReturnReflexProbes.lean#L46) and one unit calibration. It gives the very same comparison. A nonzero reading can be brought to the unit, so any extra identification would destroy the calibration. For the replacement maps, bare incidence pullback together with checks of scale consistency at the two reference positions [recovers the full scaled test](ReturnReflexProbes.lean#L104). [The joint theorem](ReturnReflexRigidity.lean#L45) states these conclusions together.

The [square-root test](ReturnReflexSquare.lean#L43) gives an exact boundary. Once the plane has been recovered, a match of \((a,b)\) by a common dilation of \((e,b)\) for axial a is equivalent to the existence of a scalar s with \(s^2=a\).

* [A closed example](ReturnReflexExamples.lean#L43) has both tables, exact incidence readback for every permitted response and a growing history eventually containing every finite batch.
* [The real example](ReturnReflexExamples.lean#L60) has both table formulas, expansion, a unique uniform unit and the 3/2 thermal response at every point. Matching \((-1,b)\) fails for every calibrated b.
* [The second example](ReturnReflexExamples.lean#L83) has both formulas, expansion, ordered products and the decay threshold. A match at the specified \(a^2=2\) would supply a missing fourth root of two.

This separates the weaker hypotheses sufficient for [the formulas](ReturnReflexSigned.lean#L70) from the common-scale law. The [growth equivalence](ReturnReflexEquivalence.lean#L78) uses extension of every nonempty finite batch with the required comparison witnesses.

An open step is to show why a primitive state preserving old relations and producing new ones must have the ambient motions and the common unit test. The projection, swap, incidence and two applications of the observation rule are mathematically specific choices in the characterization. Their necessity for an arbitrary notion of physical reproduction remains open. The comparison and response uniqueness theorems are relative to the same incidence. They do not identify all admissible incidences with each other, prove analytic completeness or select the complete CH² and CP² spaces.

## Verification

The [inventory](reflex-inventory.md) lists all 78 theorems and 18 definitions across 22 new modules. Every axiom list is empty. The [kernel log](reflex-replay.log) records 8,820 submitted declarations, including 6,702 proofs, and 93 additional generated recursors. Lean checked all 8,913 in an initially empty environment at trust level zero and rejected a corrupted proof. The checked dependency closure excludes Mathlib, opaque declarations, quotient primitives, placeholders, `Classical.choice`, `propext` and `Quot.sound`. The general results use 6,733 declarations independently of the three closed examples.

The [audit](reflex-audit.json) includes the following dependency lists. Each count includes all dependencies of the named roots and the roots themselves.

| Key | Count | Scope |
| --- | ---: | --- |
| `basis` | 37 | The [marked law](reflex-inputs.md), with 19 definition bodies, two structures with constructors and 14 logical declarations |
| `plain` | 32 | Both candidate readings and their required response rule |
| `chain` | 25 | The independent comparison conditions |
| `weak` | 52 | The solution with either polarity and a correspondence of names |
| `readings` | 1,988 | The direct selection, comparison uniqueness and single-valuedness proofs |
| `operators` | 6,727 | The degree test, law and growth equivalences and finite recording |

The first four lists contain no arithmetic, `IntrinsicSum`, `ev_relay` or previous kernel computation. The direct proofs do use the reconstructed arithmetic, the geometric `Trial` construction and earlier geometric identities. They exclude the old `JointRead`, `JointTrack`, `JointStop`, `Scan`, `Density`, `Finished`, `FullReply` and `ReturnsAt`. The separate degree and equivalence results use earlier evaluation machinery.

The [historical ledger](reflex-history.json) retains the classifications from the [previous package](ReturnExposure.zip). It accounts for 4,908 of 7,343 entries, leaving 2,435 outstanding. No new historical entries were counted. Recording at finite depths still requires proofs of the recorded propositions. All checks rely on Lean's inference rules.

Run the offline integrity and inventory checks with

~~~sh
python3 -B check_reflex.py
~~~

Fresh elaboration uses the local Lean 4.29.1 toolchain and compiled predecessors on the [recorded search path](lean_path.txt). This command then replays dependencies in a new environment and compares the results with the saved files.

~~~sh
ulimit -s 65520
python3 -B replay_reflex.py
~~~
