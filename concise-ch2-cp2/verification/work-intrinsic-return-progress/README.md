# Kernel selection and growth from each starting point

[Table classification](ReturnGrowSelection.lean#L49) · [Both signs and all histories](ReturnGrowAlign.lean#L73) · [Scale test](ReturnGrowScale.lean#L53) · [Raw conditions](grow-inputs.md) · [All statements](grow-inventory.md)

## What is selected

Write \(Q\) for incidence and \(x\sim y\) when their rows agree in every column. A correspondence covers both carriers and preserves and reflects incidence. It can relate multiple names for the same row. With unique names on both sides it is a bijective relation. None of the proofs chooses representatives globally.

For compact tables \(K,L\) satisfying the earlier **ir_table** return condition, [gr_tables](ReturnGrowSelection.lean#L49) proves

\[
 \exists G\text{ relating their incidence tables}
 \quad\Longleftrightarrow\quad
 \exists H\text{ relating their full ternary tables}.
\]

On the right \(H\) is total and onto and carries every comparison in both directions, including its output point. Marks, motions, scalar operations and even the input matching are absent from the conclusion's requirements. The proof recovers marks and motions internally.

In fact, given any incidence matching between two solutions, [one symmetry of the destination](ReturnGrowDilateCarry.lean#L42) corrects it to match their units. Turn the arriving unit onto the destination axis. Paired reach then gives two actions \(U,V\). [Admissibility at both marks](ReturnGrowDilateExact.lean#L52) forces \(U\) and \(V\) to agree up to rows everywhere. The inverse of this common symmetry finishes the correction. Thus [all possible units](ReturnGrowDilateOrbit.lean#L94) form the orbit of a unit under incidence symmetries, restricted to axes with unique names. [One matching](ReturnGrowAlign.lean#L73) carries both signed kernels, the recovered operations, quadrance, spread, exact axial steps and the histories from every initial point.

The [opposite unit example](ReturnGrowExample.lean#L38) shows the distinction. The two signed tables differ on unchanged names. A single symmetry relates both pairs of tables and all their histories. Kernel selection is therefore unique **up to correspondence within an incidence class**. A proof that all possible incidence classes coincide would have to supply the initial matching.

## Which conditions remain

The [base](ReturnGrowReturn.lean#L37) uses a binary relation, two reference names \(e,o\), and a displacement relation \(M\).

* Incidence is symmetric. The displacement is total and onto, takes \(o\) to \(e\), and preserves and reflects equality of projections on every live direction. On each step \(x\to y\), either \(Q(x,e)\) or \(y\) has a contact on the axis of \(e\). The axis consists of \(e\) and the points sharing no neighbor with \(e\).
* The [paired walks](grow-inputs.md#ge_axis) reach each radial target other than \(o\) together with the returning angular layer. They retain their crossed tests.
* Each point can be brought into axial alignment by an incidence correspondence. Only [one transverse turn](ReturnGrowTurnJoint.lean#L109) needs a crossed contact against every pair of paired motions. The earlier condition imposed this test on the alignment of each point.

[gr_return](ReturnGrowReturn.lean#L45) adds the condition that **each axial input can reach a different row**. It makes no mention of a surviving transverse comparison. [gr_exact](ReturnGrowReturn.lean#L85) proves equivalence to the [previous return law](ReturnExc.zip) on the same \(Q,e,o,M\). This is an alternative formulation of that law. Exact equality of successive tables alone has not supplied the base conditions.

## How growth fixes the scale

The [projection argument](ReturnGrowIntersection.lean#L38) gives a constructive dichotomy. A line through a point and its displaced image either preserves the transverse reading or meets the reference axis. In the latter case parallelism preserves both projections of the intersection. The two projections determine its row, and a point on the axis is uniquely named. The intersection is literally stationary. Applied to a single occupied transverse row this [produces a fixed point or the former contact test](ReturnGrowDichotomy.lean#L38), before arithmetic and the crossed comparisons. With the other conditions in place [failure of return is equivalent to an axial fixed point](ReturnGrowReturn.lean#L103).

Let \(U,V\) be a paired motion of a solution. The defining relation is \(Q(Ux,Vy)\leftrightarrow Q(x,y)\), interpreted relationally. Suppose \(U(e)=V(b)=a\) and change the displacement to \(N=U M V^{-1}\), applying \(V^{-1}\) first. [All the base conditions still hold](ReturnGrowScale.lean#L38). The [scale theorem](ReturnGrowScale.lean#L53) proves that these statements are equivalent.

1. \(b=e\).
2. \(U\) itself preserves and reflects incidence.
3. Some origin and motion give a return at \(a\).
4. Under \(N\), every axial starting point eventually gains at least one new row.

If \(b\ne e\) there is an actual axial fixed point. [Every solution](ReturnGrowDilateLift.lean#L39) admits a change with \(b=e+e\), obtained from its own arithmetic. The old step from \(-2\) to \(-1\) becomes a stationary point. [No replacement displacement](ReturnGrowScale.lean#L75) can rescue this mark. The conclusion holds [even with duplicate names](ReturnGrowExample.lean#L54). This fixes relative calibration along the tested rescalings. A physical length or temperature has not been identified.

## What grows

Let \(P_n(x)\) be the [set of rows](ReturnGrowHistory.lean#L38) reachable from \(x\) by at most \(n\) applications of the same displacement. Time and set membership are bookkeeping for the theorems. The [return input](grow-inputs.md) uses neither a clock nor a scalar type.

[Eventual growth](ReturnGrowHistory.lean#L92) requires only that each axial input gain a row at some step. The step can depend on the input. A stationary point would keep the same row through [every possible continuation](ReturnGrowHistory.lean#L83). The dichotomy therefore recovers the old return law. In the opposite direction the old law gives much more.

* [Counting](ReturnGrowCount.lean#L71) in a separated presentation identifies the position after \(n\) steps as the initial point plus the \(n\)-th unit multiple. The ordered numeral theorem used in the temperature calculation separates unequal multiples. Translation reflects equality of the projection on the reference axis. This gives [equal projections exactly at equal times](ReturnGrowTime.lean#L54) on the original points, including off-axis starts.
* [An observation on the reference axis](ReturnGrowRead.lean#L39) identifies any given time among all past and future times. It is either silence across the axis, or contact with a single specified point there. [Unequal times](ReturnGrowRead.lean#L70) have a concrete distinguishing column.
* For **every** starting point, [each successive history](ReturnGrowHistory.lean#L55) contains exactly one additional row. Restricting a fixed table to the enlarged history preserves all its earlier entries. The earlier growth theorem concerns new diagonal outputs outside the radial closure of a compact-table stage. These are different histories. Growth somewhere in the entire table has not been shown to imply eventual growth from every axial start. No thermal dynamics or cosmic expansion follows from counting the rows.

[Recording](ReturnGrowRecord.lean#L38) covers these consequences and the recovery implications at every finite depth. [Every admitted compact table](ReturnGrowRecord.lean#L63) recovers the growing motion. The implications retain their hypotheses. The full analytic CH²/CP² realization and its uniqueness, and elimination of the underlying proof theory, remain open.

## Verification

Lean 4.29.1 checked 95 theorems and five definitions in 27 modules. The [inventory](grow-inventory.md) lists each statement. The [dependency audit](grow-audit.json) gives empty axiom lists for all 100. The [replay](grow-replay.log) submits 8,350 declarations including 6,320 proofs, plus 102 generated recursors, for 8,452 checks in an initially empty kernel at trust level zero. A deliberately corrupted proof was rejected. All submitted proofs passed the project's membership and recording checks. The counts concern dependencies of this package's roots. Earlier packages retain separate counts for results outside this dependency set.

The proof dependencies exclude Mathlib, quotient primitives, opaque declarations, placeholders, propositional extensionality, classical choice and quotient soundness. The abstract statements use 5,778 declarations without the example fields. The projection argument reaches 137 declarations and the alternative on the binary relation reaches 232. Neither depends on arithmetic, a kernel formula or the crossed tests. The [input](grow-inputs.md) expands to 15 project definitions, two structures, their constructors and 13 logical declarations. The [historical ledger](grow-history.json) retains 4,908 of 7,343 statements. None of these results is counted as a replacement for the 2,435 outstanding statements.

For offline integrity, source, inventory and predecessor checks run

~~~sh
python3 -B check_grow.py
~~~

For a fresh replay using the local Lean 4.29.1 installation and compiled predecessors listed in [lean_path.txt](lean_path.txt), run

~~~sh
ulimit -s 65520
python3 -B replay_grow.py
~~~

The elaborator uses local modules. The replay checks their required declarations anew with zero imports.
