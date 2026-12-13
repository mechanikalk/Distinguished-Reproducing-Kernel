# A table that recovers its comparisons

Take a set of points represented by a Lean type \(X\). A state records
comparisons \(K(x,y,z)\), with \(z\) itself a point. No arithmetic on \(X\)
is supplied. A motion acts on both input positions. Preserving every
output label is stronger than preserving just the places where the table
vanishes. The group of such motions and the table play different roles.

## The input and the result

[InitialTable](NativeSeedInitial.lean) tests four things together.

1. Some entry \(K(x,y,z)\) exists.
2. Any two constant rows give the same output label.
3. At every constant output \(e\), the relation recovered from \(K\)
   admits marks \(f,i\) and a drawing of the original initial table.
   In each located row, the truth of its conclusion is equivalent to the
   joint truth of the inputs found at the indicated locations.
4. The observed table and the reconstruction agree at every triple.

Clause 3 is substantive. Its initial addresses include tests for incidence,
projection, reflection and the behavior of rapidly converging drawings.
The [initial drawing](../work-native-axis-script/NativeAxisInitial.lean) and
[lookup rules](../work-native-axis-lookup/NativeLookupRows.lean) precede
the new propositions. The earlier reading language uses indexed syntax.
In particular, it can express numerical and convergence tests.

**What follows.** [InitialTable.solution](NativeSeedInitial.lean) recovers a
unit, auxiliary frame, the supported propositions, both signed kernels,
and a sign for the observed table. Each pair of inputs has exactly one
output. The proof derives scalar operations, unique powers on the unit
marks, and both normalized geometric readings wherever defined. Each
of the two resulting signed tables satisfies the initial criterion again.

**What is unique.** [determined](NativeSeedInitial.lean) compares two
solutions on the same \(X\). They agree entry by entry exactly when their
decoded incidence relations agree, they share the constant output label,
and their pole tests agree. The two auxiliary frames can differ. This
leaves open whether a weaker datum forces the same incidence, unit and
sign, or a unique isomorphism class of nonempty solutions.

## From a whole table to incidence

Call \(o\) a constant row with label \(e\) when \(K(o,y,e)\) holds for all
\(y\). Write \(R(x,y)\) if an output at \((x,y)\) is itself a constant row.
A pole is detected when \(R(e,e)\) holds for a constant output \(e\).

* Without a pole the decoded incidence \(Q\) is \(R\).
* With a pole, find an origin \(o\) for \(R\) and a point \(u\) such that
  the intrinsic sum of \(x,u\) is \(o\). Test \(R(u,y)\).
  The opposite point reverses the sign of the pairing.

This definition uses a relation for the intrinsic sum and existential
witnesses. It makes sense before uniqueness has been proved.
[Negative recovery](NativeSeedCubeNegative.lean) verifies the opposite
construction. [Calibration](NativeSeedCubeCalibration.lean) also handles
the weaker geometry in which the unit may be self-incident. In that case
the observed unit column on the axis supplies the additional sign check.
The full initial criterion later rules out that ambiguity.

There is a useful distinction between two fixed-point statements. The
[closed-table theorem](NativeSeedFixed.lean) requires the geometric tests,
agreement of constant labels and the reconstruction equation. With one
entry it gives total, single-valued outputs. The empty table also satisfies
those closure clauses. The initial criterion supplies the geometry through
the earlier row equations and separately asks for an entry. The existence
of an arbitrary proposition in the surrounding logic does not by itself
provide that entry.

## How the projective geometry produces arithmetic

An empty incidence row represents zero. Equal points or points with no
common incident neighbor are radial to one another. The scalar axis consists
of the points radial to \(e\). A probe through \(k\) compares rows on every
point radial to \(k\).

* [Addition](NativeSeedLinesSum.lean) is read from total relations with
  neutral origin which respect agreement under the probes. A reversible
  witness allows the geometric proof to solve translations.
* [Multiplication](NativeSeedLinesScale.lean) is read by a total radial
  relation preserving probe agreements. A relation sending \(e\) to \(a\)
  sends the scalar \(b\) to \(ab\). The result is independent of the witness.
* Subtraction solves the corresponding sum equation. The inverse of a
  nonzero scalar solves \(ab=e\). The [laws](NativeSeedArithmetic.lean)
  give existence, both orders, uniqueness and cancellation. The two
  idempotents give the bits. Conjunction uses the product, disjunction
  uses \(a+b-ab\), and complement uses \(e-a\).

The geometric derivation uses [incidence tests and reversible motions](NativeSeedLinesGrid.lean),
a reflection, exclusion of a four-corner incidence rectangle, and the
ability to reverse incidences on one distinguished row. [Reversal](NativeSeedReversal.lean)
forces commutative multiplication and symmetry of all incidences. A
separate [directional theorem](NativeSeedDirections.lean) derives the
rectangle exclusion and reversal together when each point can be
sent to the scalar axis by an incidence relabeling. It also gives
separation of point representatives. This motion condition is additional.

The pairing \(H(x,y)\) is the scalar whose incidence tests against every
scalar \(s\) agree with the tests of \(x\) against every realizing multiple
\(sy\). For a probe with coordinates \((1,c)\), the readings on \(f\),
\((0,b)\) and \((a,b)\) are respectively
\[
  \overline c,\quad b\overline c,\quad a+b\overline c.
\]
The [slice theorem](NativeSeedSlice.lean) proves the equivalence in both
directions. The [limit theorem](NativeSeedLimits.lean) uses the same slice
under changes of coordinates fixing the first mark. Preserving these
comparisons at the limit suffices for the three operation tests. The
existence of limits and the coverage condition on incident scalar pairs
remain part of the criterion.

## Marks, powers and the boundary of recursion

[Mark](NativeSeedPower.lean) is the least predicate containing zero and
closed under a step by \(e\). The graph of powers starts at \(e\) and steps
by multiplication by the base. These definitions use predicates on
points. No external number selects an exponent.

Before any completion argument the following are equivalent.

* No unit step from a mark returns to zero.
* No grid point labelled by two marks is self-incident.
* Every scalar base has a unique power at every mark.
* For every initial point and transition relation, a relation solving
  the recursion equations exists. A total, single-valued transition on
  allowed values gives a unique value on each mark.

The [finite argument](NativeSeedIterationFinite.lean) shows that a return
makes the marks finite. Opposite pairs and their squares then force
a representation of \(-1\) as the sum of two marked squares. The
[loop proof](NativeSeedIterationLoop.lean) supplies a witness in each
direction. The [iteration proof](NativeSeedIteration.lean) identifies the
third power with two multiplications when the no-return test succeeds.
The raw cube always uses just the two multiplications.

## Quadrance and spread

Write \(1\) for the recovered unit. In the convention of this development,
put \(F_\pm(x,y)=1\pm H(x,y)\) and \(D_\pm=F_\pm(x,x)F_\pm(y,y)\).
The [projective formulas](../work-native-frame-recovery/NativeFrameCalculus.lean)
give the two readings together.
\[
 s_\pm(x,y)=\frac{F_\pm(x,y)\overline{F_\pm(x,y)}}{D_\pm},
 \qquad q_\pm(x,y)=1-s_\pm(x,y).
\]
Here \(s\) is spread and \(q\) is quadrance. The [measurement theorem](NativeSeedMetric.lean)
proves existence exactly for \(D_\pm\ne0\), uniqueness there, symmetry,
invariance under conjugation and \(q+s=1\). On that domain compact
spread vanishes exactly at incidence. Negative spread vanishes where
\(H(x,y)=1\). The unit is on the negative boundary.

For example, at the origin and the unit, the compact numerator is \(1\)
and the denominator is \(1+1\). When that sum is nonzero both readings
are its reciprocal. At the same arguments the negative denominator
vanishes. Assigning a value to a normalized reading there would lose
the boundary test.

The [two tables](NativeSeedCube.lean) are \(F_+^3\) and the reciprocal of
\(F_-^3\), with a zero output at a zero reciprocal denominator. This last
convention applies to the table, separately from the normalization of
quadrance and spread.

## In the other direction, from measurements to arithmetic

[The feedback theorem](NativeSeedFeedback.lean) starts with a relation
\(M(x,y,q,t)\) recording quadrance \(q\) and spread \(t\) on the same
point carrier. The comparison
\[
  Q_M(x,y)\quad\Longleftrightarrow\quad
  \exists q,t,a,\ M(x,y,q,t)\land M(x,x,t,a)
\]
uses only a repeated label. It says that the spread of the pair equals
the diagonal quadrance at \(x\). No zero or unit label is supplied.

The exact hypothesis [PartialReadings](NativeSeedMeasured.lean) is that
the decoded \(Q_M\) satisfies the geometric tests for some marks and
each recorded entry agrees with its compact projective formula. This
is a consistency test on the observed data. Missing entries are allowed.
They cannot be arbitrary deletions if those deletions destroy the
geometry of \(Q_M\).

The proof uses both constraints. If \(Q_M(x,x)\) held, the definition
would give a diagonal measurement. Correctness of that measurement
gives an invertible denominator, excluding \(Q_M(x,x)\). Consequently
no point is self-incident. The consequences are useful even before
the limit tests are introduced.

* The same incidence can be read by comparing pair quadrance to diagonal
  spread. The unique diagonal spread label is the unit.
* Every compact denominator is invertible. The marked-grid test gives
  no return, so the powers are single-valued.
* [from_measures](NativeSeedFeedback.lean) recovers arithmetic and both
  signed kernels. Filling in all compact measurements reproduces the
  same incidence. Applying the fill operation a second time changes no
  entry. Among consistent total extensions preserving the decoded
  incidence, this completion is unique.
* Conversely, for a reciprocal panel the compact metric passes this
  consistency test exactly when there is no self-incidence. Under the
  matching-samples condition, [table_to_measures](NativeSeedFeedback.lean)
  carries the compact table through quadrance and spread back to the
  identical compact table.

This is a way to recover arithmetic from measured comparisons.
It still requires the incidence and correctness tests. A sparse list
of numerical distances alone does not satisfy those hypotheses by
definition.

## Symmetries, anisotropy and the remaining gap

On the completed compact branch the [three samples](../work-native-frame-recovery/NativeFrameSamples.lean)
at \(x\) are taken at \((x,x),(-x,x),(2x,x)\). Under the positive-mark
norm condition, equality of those triples is equivalent to being in the
same orbit of a table action. The [isometry construction](NativeSeedAlign.lean)
writes corresponding points as \(tx+d\) and \(ty+d\) with
\(H(d,x)=H(d,y)\). Equal diagonal pairings then force preservation
of every pairing. The actions are relations on incidence rows, allowing
multiple representatives. This differs from a single chosen relabeling
of all representatives.

The [orbit theorem](NativeSeedOrbits.lean) proves that if each point of
the unit column matches an axial point in the three samples, then every
point admits a table action onto the axis. The converse holds too. This
gives complete compact readings. The column condition remains to be
derived from weaker premises.

An [interpreter](NativeSeedTraceExpr.lean) assigns points simultaneously
to expressions built from zero, the unit, the orientation mark and a
binary shift. On nonzero \(y\) this shift reads \(x-1/\overline y\).
On zero it returns \(x\). Under the earlier rules a simultaneous interpreter
is equivalent to uniform drawing of the codes. Each expression separately
has a unique value. Constructing one function assigning them all is an
additional obligation in this proof. With such a function the [paired
approximation proof](NativeSeedPositiveRoot.lean) constructs a fixed
square root of each positive numeral and yields
\(H(x,x)=0\iff x=0\). Here zero means an empty row. This argument uses
indexed bounds. Full exclusion of \(H(x,x)=-1\) on arbitrary points still
requires a further condition in this development.

## Which proof returns the inputs?

[InitialRows.constraints](NativeSeedInitial.lean) takes the located
row equations and uses the backward implications at addresses 15, 1
and 14. Together they give
\[
\begin{aligned}
 \mathrm{Fork}&\Longrightarrow\mathrm{LeanPencils},\\
 \mathrm{LeanPencils}&\Longrightarrow\neg\mathrm{Box}\ \land\ \mathrm{PointTests},\\
 \neg\mathrm{Box}&\Longrightarrow\mathrm{PencilMoves}\ \land\
                   \mathrm{Reflection}\ \land\ \mathrm{Projection}.
\end{aligned}
\]
[Pressure](../work-native-polar-positivity/NativePositivePressure.lean)
packages these implications. The initial predicate and the derivation of
these implications avoid the later checker and the bundled three rules.
They retain the substantive earlier point tests. The comparison with
the three local rules comes next.

The [enlarged book](NativeSeedSolution.lean) carries the results through
the original supported interpretation at every accepted level. Its reverse
direction can project the original inputs from a stored report. The
[readable-address route](NativeSeedSupport.lean) bypasses that report
but uses an earlier certificate in ruling out an alias. The initial-row
route above avoids both dependencies up to the joint constraints.

The kernel replay verifies the resulting conditional theorems with no
Lean axiom dependencies. The tests still use logic, equality, inductive
types and the Lean kernel. Internal support of propositions is a result
about this language. A foundation for all mathematics or physics from
an unqualified symmetry or existence principle remains unproved.
