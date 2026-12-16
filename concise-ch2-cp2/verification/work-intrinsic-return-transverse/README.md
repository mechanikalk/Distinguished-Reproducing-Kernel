# What selects the two kernels

[Calibration test](ReturnTransCompare.lean#L57) · [Opposite unit](ReturnTransOpposite.lean#L44) · [Selection](ReturnTransRecovery.lean#L57) · [All statements](trans-inventory.md) · [Expanded hypotheses](trans-inputs.md)

## What is unique

Fix a binary incidence relation \(Q\) on named points. Compare two admissible readings of that same relation. They may choose different origins, units and auxiliary directions. Suppose their unit motions send the same \(x\) to \(y\) and \(z\). Write \(y\sim z\) when the incidence rows agree at every column. Lean proves

\[
 y\sim z \quad\Longleftrightarrow\quad e=a
 \quad\Longleftrightarrow\quad K^+_e=K^+_a
 \quad\Longleftrightarrow\quad K^-_e=K^-_a .
\]

Here table equality means pointwise equivalence of the output predicates. Write \(h\) for the recovered pairing and normalize the chosen unit to \(1\). The two formulas are

\[
 K^+(x,y)=(1+h(x,y))^3,\qquad
 K^-(x,y)=\frac{1}{(1-h(x,y))^3}.
\]

The second formula applies off its pole. The algebraic relation assigns zero at the pole. No claim about selecting an analytic domain follows from that convention.

The [unit equivalence](ReturnTransCompare.lean#L39) already holds before commutativity. Both motions add their own unit. Cancellation in the same intrinsic sum identifies those units from one common displacement. On charts, the compact table fixes its unit. The reciprocal operation is involutive on the returning pair, so equality on the reciprocal side also fixes the compact side. The [comparison of actual replies](ReturnTransCompare.lean#L81) allows independent choices of both marked seeds and both productive replies.

**A common unit within one evaluation and a common unit between two evaluations are different claims.** For every [simultaneous return](ReturnTransJoint.lean#L39) satisfying the weak separation condition **Thin**, the [opposite choice](ReturnTransOpposite.lean#L44) is also possible on the same \(Q\) with the same origin. It changes both tables on the original names. It reverses each step up to incidence rows and disagrees with the original step at every input. The compact tables admit exactly the same transports, and a symmetry carries one description to the other. Thus this is a freedom of labeling. It does not exhibit two inequivalent analytic geometries.

## How to obtain the comparison from reproduction

In the [pinned previous package](ReturnKeep.zip), **kp_select** starts with three possibly different tables \(K,L,A\) and the conditions

\[
 K \xrightarrow{\mathrm{FullReply}} L
   \xrightarrow{\mathrm{FullReply}} A,\qquad
 Q_K=Q_L=Q_A .
\]

Here \(Q_K\) denotes the incidence extracted from a table, ignoring edge direction. The proof recovers the marks, selects the compact comparison and determines its reciprocal partner. A further full reply preserves the compact table. A separate row operation gives the reciprocal partner. **FullReply** checks a trial, including paired motions and a stable exchange, and requires a productive joint reading. Merely writing \(K'=K\) does not supply these tests.

For a marked \(Q,e,o\), keep only the entries \(S(x,y,z)\) given by
\[
 (Q(x,y)\land z=o)\lor(x=o\land z=e).
\]
The [return theorem](ReturnTransCompare.lean#L99) proves that each of the following conditions is equivalent to the other two.

1. A full reply to \(S\) has incidence \(Q\), with exactly one possible spread reading at \((o,o)\). Its value is unspecified.
2. There are two successive full replies beginning at \(S\) and both have incidence \(Q\).
3. Some displacement satisfies [tr_chart](ReturnTransChart.lean#L38).

Consequently either reproduction test supplies the geometry needed for the comparison. The [selection theorem](ReturnTransRecovery.lean#L57) proves existence of a reply and identifies **every** full reply to that seed, its reciprocal partner and the unique unit throughout finite evaluations. The [record theorem](ReturnTransRecovery.lean#L72) includes the power test \(2^n=K^+(e,e)\iff n=3\), projective quadrance and spread, the recovered chart and point logic. The theorem for independent natural exponents on the two sides is **sh_select** inside the preceding ReturnShift archive. These results use no enumeration of candidate families.

## What the new geometric proof needs

* A radial point of \(e\) is \(e\) itself or a point sharing no neighbor with \(e\). A transverse point has no contact with any radial point of \(e\). The [step](ReturnTransBase.lean#L39) is a total, onto relation \(M\) preserving and reflecting agreement of projections in every live direction. It sends \(o\) to \(e\). One step \(u\mapsto v\) must keep contact with a single transverse \(f\). For every step \(x\mapsto y\), either \(Q(x,e)\) holds or \(y\) contacts the radial set of \(e\). This last alternative is still an explicit requirement.
* A [local calibration](ReturnTransOrigin.lean#L39) places \(o\) on the radial set of \(e\), excludes \(Q(e,e)\) and exhibits a predecessor of \(o\) touching \(e\). Given symmetry, the step and paired access to the remaining radial targets, [the origin has no contacts](ReturnTransOrigin.lean#L61). In the reverse direction a silent origin and the step [supply the predecessor](ReturnTransBase.lean#L45).
* The [plane conditions](ReturnTransPlane.lean#L43) also require **Thin** (equal rows imply double-negated equality), turns into alignment, angular return, and access and uniqueness for the live radial targets. Under these joint conditions, the single occupied transverse contact yields [every transverse slide](ReturnTransPlane.lean#L79). The proof [finds a direction of agreement](ReturnTransLines.lean#L54) for an arbitrary step. If this direction touches the axis, [intersection with the occupied row](ReturnTransMeet.lean#L64) would give [a fixed row](ReturnTransDetect.lean#L61), which is impossible. [Angular return](ReturnTransShorten.lean#L66) relates the remaining directions.
* This gives [a projective spine and anchor](ReturnTransPlane.lean#L65). The same motion is [addition by the unit](ReturnTransEarly.lean#L38), with exact equality on the axis and [no fixed row](ReturnTransEarly.lean#L69). These proofs precede the test for commutative multiplication.
* For each **pair** of paired motions, the two orders of composition must have a crossed contact. One contact per pair suffices. The two product paths are aligned, so the shared contact [forces equality of products](ReturnTransOrder.lean#L61). This condition on the plane is [equivalent to uniform reading across frames](ReturnTransOrder.lean#L88) and [equivalent to existence of a retained answer with calibrated spread](ReturnTransRecovery.lean#L43). One universal witness for all pairs is never postulated.

## What remains open

The [stronger condition](ReturnTransJoint.lean#L39) asks each live radial target to be reached by a paired walk as its angular layer returns, and requires turns with crossed comparisons. It needs no **Thin** hypothesis. It [recovers the earlier binary datum](ReturnTransJoint.lean#L79) and [records the return and decoding rule](ReturnTransRecovery.lean#L101) at every finite depth. Recording preserves the logical hypotheses of a proof.

* [One closed example](ReturnTransModels.lean#L58) has the two distinct partners, a unique consistent unit, involutive exchange and the crossed test, yet admits no stronger simultaneous return at any marks.
* [Another closed example](ReturnTransModels.lean#L39) satisfies even the stronger return, with both opposite choices, on a carrier enumerated by the natural numbers. The return conditions have not supplied the completion or its uniqueness needed to identify the full analytic CH² and CP². A consistent unit in the tables also leaves the interpretation as a physical length open.

## Verification

Lean 4.29.1 verified 62 theorems and six definitions in 19 modules. All 68 axiom lists are empty. The [kernel log](trans-replay.log) records 8,325 submitted declarations including 6,309 proofs, plus 102 generated recursors. The kernel checked 8,427 declarations at trust level zero and rejected a deliberately corrupted proof. All 6,309 submitted proofs passed the project's membership and finite-depth recording checks.

The [audit](trans-audit.json) excludes Mathlib, quotient primitives, opaque declarations, placeholders, propositional extensionality, classical choice and quotient soundness from the checked dependencies. The general results reach 6,453 declarations without the example field models. The stronger input **tr_joint** reaches 32 declarations, with [15 project definitions](trans-inputs.md), two structures with constructors, and 13 logical declarations. The separate dependency checks for the origin, slides and early addition exclude commutativity, the two kernel formulas and the completed chart condition.

The pinned predecessor proofs are included in the archive chain. The file **ReturnKeepLoop.lean** contains **kp_select** and **ReturnKeepCompare.lean** contains **kp_independent**, which proves agreement of both signs for two returns from one single-valued partial table. The independent exponent test is in **ReturnShiftSelection.lean** inside **ReturnShift.zip**.

The [historical ledger](trans-history.json) retains 4,908 of 7,343 statements. The 2,435 outstanding statements remain open. This package adds new results without claiming historical replacements.

Run the offline evidence and predecessor checks with

~~~sh
python3 -B check_trans.py
~~~

To repeat the proof replay with Lean 4.29.1 and the compiled predecessor modules listed in [lean_path.txt](lean_path.txt), run

~~~sh
ulimit -s 65520
python3 -B replay_trans.py
~~~

The local modules support elaboration. The replay separately submits the proof dependencies to a new kernel environment. Empty axiom lists are relative to Lean's type theory. They do not turn the geometric hypotheses into unconditional theorems.
