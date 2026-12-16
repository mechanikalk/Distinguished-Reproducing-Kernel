# Reproducing an entire table from local comparisons

**A separate scale for each ordered pair can be replaced by one scale for the whole change.** For each allowed change M, that scale works simultaneously on both inputs of every pair. Different changes can require different scales. In Lean the [local condition](ReturnExposureSample.lean#L40) puts the existential quantifier for the scale inside the quantifier over pairs. The [uniform conclusion](ReturnExposureSite.lean#L67) puts it outside. The [equivalence](ReturnExposureColumnTest.lean#L87) is constructive.

## Which observations are compared?

Start with binary incidence Q. A point y is silent along k when no point on k's radial line is incident with y. In the pair (x,y), allow a change from x to u if x and u give the same readings along every line on which y is silent. Allow the analogous change in the second slot. Tests give a common answer on the diagonal. Write \((x,y)\sim(u,v)\) when every [test satisfying these rules](ReturnExposureBase.lean#L39) transfers from the first pair to the second. Transfer in the reverse direction is proved.

A [permitted change](ReturnExposurePull.lean#L39) M is a total relation on point names. For each probe of the changed state, one probe of the old state must give the same answers at every input, including tests after every allowed dilation. This includes changes with coincident images. A dilation moves each point on its own radial line and respects equal projection readings. These definitions require no coordinates.

[The marked law](ReturnExposureLaw.lean#L40) has three inputs.

* [Ambient geometry](ReturnExposureSite.lean#L40) requires symmetric incidence, the stated row separation, an origin, a parallel displacement, turns by probe symmetries that reach the reference axis, a contact or silence alternative there, and access to its live points by paired line motions with unique names.
* [Unit consistency](ReturnExposureRank.lean#L44) asks for one point b such that \((e,b)\sim(z,b)\) with z on the reference line implies \(z=e\). Only this one comparison is calibrated.
* [Local reproduction](ReturnExposureSample.lean#L43) asks that for each M and each pair (x,y) there be a dilation D for which \((Mx,My)\sim(Dx,Dy)\). This notation suppresses the witnesses for point names.

These requirements jointly [characterize the earlier geometric return law](ReturnExposureLaw.lean#L46). The marked law does not assume a count of fixed directions, a transverse point, an angular recurrence, a scalar field, a table, a power, or a temperature. The [complete dependency list](exposure-inputs.md) makes the ambient requirements explicit.

## Why the joint condition has force

1. **Dimension.** The unit condition excludes collapse onto one direction. A [projection and displacement](ReturnExposureSeparationAxis.lean#L77) produce a live point silent on the reference line. [Alignment survives each allowed change](ReturnExposureSeparation.lean). Applying the local test to inverse turns forces [all points silent there to be aligned](ReturnExposureSite.lean#L84). The original two-axis chart follows.
2. **Commutation.** [Every permitted change respects pair equivalence](ReturnExposureNatural.lean#L85). In particular one can [replace the recovered frame](ReturnExposurePull.lean#L46) by the calibrated pair. Any ambiguous loop at the recovered unit would survive there, violating unit consistency. This [forces commutative multiplication](ReturnExposureUnit.lean#L50) and the earlier upper bound on fixed directions.
3. **Uniformity.** On this chart, equivalence of pairs is exactly [equality of their oriented areas](ReturnExposureEffect.lean#L52). Each permitted change has a unique factor z on all areas, [measured by changing one input](ReturnExposureScale.lean#L77). The same dilation of factor a on both inputs gives the factor \(a^2\). The calibrated pair has nonzero area, so a [single match there](ReturnExposureSample.lean#L74) implies \(a^2=z\). That equality makes the dilation work on every pair. Every scalar occurs as some effect, giving [the square-root criterion and lower fixed-direction bound](ReturnExposureRoots.lean#L67). [Finite extension](ReturnExposureOutput.lean#L47) follows for every nonempty batch, with all required comparison witnesses.

## The kernel without a clock

For the weaker [input](ReturnExposureUnit.lean#L79), one may ask instead that every ordered pair have an equivalent representative with fixed first point e. This condition with the ambient tests and unit is equivalent to [reproducing a change by acting on one input](ReturnExposureKernel.lean#L43).

The [update](ReturnExposureDeflect.lean#L56) compares with reversed incidences to calibrate a displacement. The displacement at every indistinguishable pair has to agree with the dilation used on the intermediate result. This update is independent of the named unit. [Exchanging x and y](ReturnExposureAdjoint.lean#L49) gives the adjoint action on the recovered pairing.

The [kernel](ReturnExposureEffect.lean#L49) measures the update by its effect on all ordered pairs. Once arithmetic is available, write h for the recovered pairing and \(t=1+h(x,y)\). In coordinates the map is

\[
  w\longmapsto t\,\big(w+h(w,y)x\big).
\]

Scaling each of the two coordinates contributes \(t^2\). The inner rank-one change contributes \(1+h(x,y)=t\). The effect is the product, including the collapsed case \(t=0\). For the [second reading](ReturnExposureUndo.lean#L45), use the opposite of x. Look for a single dilation on the first output that restores **every** original pair observation. When the change collapses all areas, assign the origin. The [undo theorem](ReturnExposureUndo.lean#L48) proves that this rule gives a genuine reciprocal at every nonzero effect. The [joint conclusion](ReturnExposureSigned.lean#L58) proves existence and uniqueness of both readings for every pair. The formulas are

\[
 K(x,y)=(1+h(x,y))^3,\qquad
 L(x,y)=\operatorname{inv}_0((1-h(x,y))^3).
\]

The total inverse returns zero at the pole. This convention makes the relation total and makes no assertion of an inverse for zero. The second reading [agrees with the partner obtained by shifting probes](ReturnExposureSigned.lean#L72). The [independent exponent test](ReturnExposureOutput.lean#L63) forces both natural exponents to equal three at an interior comparison constructed in the proof. This test and the [agreement with the older evaluation](ReturnExposureKernel.lean#L80) connect the new construction to existing results.

## One column suffices

The [restricted criterion](ReturnExposureLaw.lean#L56) uses turns and the updates from one column. For a turn it suffices to be able to read a pair with its first input on that input's turned axis. For updates, take only \((x,e)\) on the reference line away from incidence. Check each update on the **same single calibrated pair**. The common dilation can depend on x.

For any nonzero a there is an axial x with \(1+x=a\). A match on the calibrated pair supplies a factor s with \(s^2=a^3\). Hence \((s/a)^2=a\). This [forces a common scale for all pairs](ReturnExposureColumnTest.lean#L54) for every permitted change, even changes outside the original column.

* A [closed model](ReturnExposureExamples.lean#L39) satisfies the law, yields both signed tables and has a growing sequence of finite stages eventually containing each finite batch.
* In the [real example](ReturnExposureExamples.lean#L55), \(1+x=-1\) gives a failure for every possible calibrated pair. This example still has expansion, a unique uniform unit, the single-slot response and the 3/2 thermal response at every point.
* In the [second example](ReturnExposureExamples.lean#L76), \(1+x=a\) with \(a^2=2\) fails for every calibrated pair. It has ordered products and the decay threshold, and lacks the 3/2 response at the unit. A match would supply a fourth root of two.

[The unmarked formulation](ReturnExposureFixed.lean#L40) allows either polarity and duplicate names through a correspondence of rows. [Readback](ReturnExposureFixed.lean#L67) recovers the two tables on either side and agreement of the unit, quadrance and spread. The [finite record](ReturnExposureFixed.lean#L74) includes both the equivalence to the previous law and the computation and common-scale theorems.

## Exactly what has been selected?

Fix a relation Q and reference e satisfying [the input](ReturnExposureUnit.lean#L79) at some origin. The kernel construction has no parameter for a field, an exponent or a choice among symmetric spaces. Both formulas already follow at this stage. For the full law, the [selection theorem](ReturnExposureFixed.lean#L62) gives an if and only if for every proposed pair of tables at an admissible unit. The [response theorem](ReturnExposureSigned.lean#L76) supplies an accepted pair. Any two such pairs agree at every entry.

Three questions survive this result.

* Why must a growing state with a consistent metric admit those motions, that class of comparisons and the local match? In particular, testing every change that pulls probes back is stronger than preserving comparisons under a given symmetry. The [real example](ReturnExposureExamples.lean#L55) separates the elementary expansion and uniform unit requirements from the local match. The [stronger extension criterion](ReturnExposureOutput.lean#L47) includes extra witnesses and is equivalent to the match under the weaker input.
* Why must reproduction use this update and read its effect on ordered pairs? The definition uses incidence and the relational construction of sums. There is no proof here that every other way of turning an arbitrary state into a comparison table is forced to use this rule.
* Why should different admissible incidences give the same complete geometry? These proofs recover a plane and scalar operations internally. Even universal square roots in the scalar system do not establish analytic completeness. The identification of the complete spaces CH² and CP² remains open.

## Verification

The [inventory](exposure-inventory.md) gives all 113 theorems and 26 definitions from the 25 new modules. Every declaration has an empty axiom list. The [replay](exposure-replay.log) checked 8,744 submitted declarations including 6,644 proofs, plus 93 generated recursors, for 8,837 in an initially empty environment at trust level zero. A corrupted proof was rejected. The [audit](exposure-audit.json) has the full dependency signatures. The checked closure excludes Mathlib, opaque declarations, quotient primitives, placeholders, `Classical.choice`, `propext` and `Quot.sound`. The general results use 6,671 declarations independently of the three closed examples.

The dependency lists in the audit distinguish the definitions from their proofs.

| Key | Declarations | Roots and scope |
| --- | ---: | --- |
| `basis` | 41 | `ev_law` including 23 [definition bodies](exposure-inputs.md), two structures with constructors and 14 logical declarations |
| `plain` | 37 | The joint dependencies of the two evaluators, including the incidence construction of sums |
| `chain` | 34 | The one-column test |
| `weak` | 65 | The unmarked solution using either polarity, with the partner obtained by shifting probes |
| `readings` | 1,922 | [Both direct formula proofs](ReturnExposureSigned.lean#L58), uniqueness of the readings and the common dilation |
| `operators` | 6,417 | The joint proof dependencies of the exponent test, equivalence with the previous law and extension criterion |

The direct proof includes the geometric `Trial` construction in the plane reconstruction. Its dependencies exclude the older `JointRead`, `JointTrack`, `JointStop`, `Scan`, `Density`, `Finished`, `FullReply` and `ReturnsAt`. The equivalences back to prior work still use the older machinery. Recording a proposition at all finite depths requires a proof. The checks rely on Lean's inference rules.

The [historical ledger](exposure-history.json) retains the classifications from the [pinned predecessor](ReturnProjectivity.zip). It accounts for 4,908 of 7,343 entries, leaving 2,435 outstanding. The new results receive no automatic credit towards that backlog.

Run the offline checks, including the archived predecessors, with

~~~sh
python3 -B check_exposure.py
~~~

The next command elaborates the combined source using the local Lean 4.29.1 toolchain and the compiled predecessors listed in [lean_path.txt](lean_path.txt). It then replays the proof dependencies in a fresh environment and compares the results with the saved files.

~~~sh
ulimit -s 65520
python3 -B replay_exposure.py
~~~
