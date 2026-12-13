# Projective measurements and the column criterion

Let \(Q(x,y)\) denote incidence, \(e\) the unit on the first line and \(o\)
the point with an empty incidence row. Write \(A(o,x)\) for **one** of
the two compact measurements at \(x\) from \(o\). In Lean the statement
that this reading exists and equals \(b\) is `A o x b`. All four letters
denote points of the same carrier. The word “column” below refers to
points with the same comparisons against the first line as \(e\). In
coordinates they have the form \((1,v)\).

The new test asks whether every point in this column has a reading from
the origin that also occurs on the first line.

\[
  \forall x\ \bigl(\mathrm{Same}_Q(e,e,x)\ \Longrightarrow\
  \exists y,b\ \mathrm{Radial}_Q(e,y)\land A(o,x,b)\land A(o,y,b)\bigr).
\]

Both readings must exist. Requiring equality only when both are defined
would lose the nonvanishing argument.

## Why a single column matters

As a concrete example, take \(x=(1,1)\). In conventional complex
coordinates the compact spread from the origin is \(1/3\) and the
quadrance is \(2/3\). A point \(y=(w,0)\) with either matching reading
has \(N(w)=2\). This example illustrates the labels. It contributes no
number, square root or point to the Lean input.

For the general argument, use scalar notation for the graphs obtained
from geometry. Write \(P(x,y)=\langle x,y\rangle\),
\(N(w)=\bar w w\) and \(H_\pm(x,y)=1\pm P(x,y)\). On their domains the
[projective formulas](../work-native-frame-recovery/NativeFrameCalculus.lean)
give

\[
 t_\pm(x,y)=\frac{N(H_\pm(x,y))}{H_\pm(x,x)H_\pm(y,y)},\qquad
 q_\pm(x,y)+t_\pm(x,y)=1 .
\]

Here \(t\) is the point-line spread used in this development.
An inverse must be witnessed. For the compact sign, at the origin,
\(t_+(o,x)\) is the inverse of \(1+P(x,x)\).
[reading_radius](NativeBasisRadius.lean) proves that equal readings are
equivalent to equal self-pairings whenever the readings exist. It works
with either \(q_+\) or \(t_+\).

1. For \(x=(1,v)\), matching a point \(y=(w,0)\) gives
   \(N(w)=1+N(v)\). Thus the column condition closes the norm image
   under adding the unit.
2. [sum_norms](NativeBasisSum.lean) closes the image under arbitrary
   sums. For nonzero \(u\), use the norm of \(v/u\) and multiply the
   result by \(N(u)\). The zero case uses the identity law.
3. [clean_of_column](NativeBasisClean.lean) rules out self-incidence.
   A loop would give a diagonal value \(-1\). A diagonal is a sum of
   two norms, so \(-1\) would itself be a norm. Adding it to itself
   would give \(N(v)=-2\). Then the column point \((1,v)\) would have
   diagonal value \(-1\), making its measurement from the origin
   undefined. The column test supplies precisely this measurement.
4. With loops excluded, the grid shows that a sum of two norms can
   vanish only when both inputs are zero. Representing the first two
   norms by one norm gives the three-coordinate result.
5. Conversely, three-coordinate definiteness rules out loops. Closure
   under sums supplies an axial representative of every diagonal.
   All compact readings exist, so the representative has the same
   reading from the origin.

Thus [column_exact and both_readings](NativeBasisDefinite.lean) prove
that the column test is equivalent to **three-coordinate anisotropy
and closure under sums of norms**, under the geometric hypotheses.
It then holds for every point and for both channels. The minus sign
retains its domain restriction.

## Where the arithmetic comes from

[Geometric](../work-native-projective-closure/NativeSeedGeometric.lean)
requires the incidence and grid conditions, reversible shifts and
dilations, reflection, exchange and the exclusion of a box. These are
substantial geometric conditions. The test uses three frame points
\(e,f,i\). [Centered](NativeBasisDefinite.lean) applies the column test
to the quadrance graph **computed from \(Q,e\)**. No observation table,
numerical field or measurement function is supplied to `bootstrap`.

First the incidence formulas define candidate operations on the line.
Addition uses a translation compatible with the comparisons at every
probe. Multiplication sends \(y\) along a dilation taking \(e\) to \(x\).
Subtraction solves an addition equation, conjugation is read from
incidence, and an inverse solves \(xy=e\). These graphs also define the
pairing and measurements. This order matters. The definition of
quadrance already uses the geometric operations.

[bootstrap and from_column](NativeBasisArithmetic.lean) prove total,
unique compact readings and the converse reconstruction. Given only
the resulting pair \(M(x,y,q,t)\), a diagonal spread labels the unit,
and incidence is detected when the spread at \((x,y)\) equals the
quadrance at \((x,x)\). Applying the projective formulas to this recovered
incidence gives the original operation graphs pointwise. The reads also
return both signed kernels. Filling the paired table again changes no entry.

| Recovered graph | Checked law |
| --- | --- |
| Addition, subtraction and multiplication | Unique values on the scalar line, identities, commutativity of addition and multiplication, associativity, distributivity and subtraction by the opposite |
| Reciprocal | A unique two-sided inverse for each nonzero scalar and cancellation of a scale by its inverse |
| Exponentiation | A unique value for a scalar base at each mark generated from zero by unit steps |
| AND and OR | Idempotent scalars are precisely zero and the unit. Product and sum minus product give the truth tables |

The [laws](../work-native-projective-closure/NativeSeedArithmetic.lean)
and [mark recursion](../work-native-projective-closure/NativeSeedPower.lean)
are relational. The power claim concerns marked exponents. AND and OR
concern the two scalar bits. Neither statement quantifies over arbitrary
real exponents or removes Lean's propositional connectives.

## Recovering the larger system

The direct column proof uses no limit hypothesis. A second set of
theorems connects the geometry to the earlier solution and its checker.

- [Intrinsic](NativeBasisCriteria.lean) combines `Geometric`, an
  incidence correspondence carrying \(e\) to \(i\), coverage of one
  endpoint of each radial incidence, and closure of joint probe readings
  on streams with point outputs. [turn_of_motion](NativeBasisMotion.lean)
  forces incidence between \(i\) and its opposite. With reflection this
  gives \(i^2=-1\). [Measured.turning](NativeBasisMeasure.lean) obtains
  the same result from equal origin readings for \(e,i\).
- A cycle of unit steps would make every mark a sum of two marked
  squares. The [finite argument](NativeBasisSquares.lean) and
  [positive gap](NativeBasisCircle.lean) then put zero in every positive
  ball around one. The [constant zero run](NativeBasisFresh.lean)
  would have one as a limit. Closure applied to the zero sum excludes
  that outcome. This proves `NoReturn` without presupposing numeral
  uniqueness or a characteristic.
- [Finite expression evaluation](NativeBasisCompile.lean) and
  [stream comparison](NativeBasisStreams.lean) recover the previous
  tests. `Intrinsic` is equivalent to `Three` and to the initial rows.
  The definitions use point marks and state evolution. The comparison
  proofs use the earlier integer codes and natural indices. A stream
  emitting expressions and a stream emitting points are distinct data.
  `Full` extends the test to all fast printed graphs. It is equivalent
  to the earlier `Flow.Ready`. Realizing every fast printed graph by a
  point stream suffices for that extension.
- [single_channel](NativeBasisTable.lean) equates the centered signed
  table condition with recognition of either untagged compact channel
  and agreement with its signed readout. The contact decoder uses a
  label attained somewhere and absent from some row. [Sparse](NativeBasisSparse.lean)
  also treats partial measurements with a diagonal reference, the
  requisite matches, coverage and closure. Measured extensions using
  the same recovered contacts agree entry by entry.
- [Table.output](NativeBasisTable.lean) recovers the sign and signed
  kernel directly from the exact row equations. [combine](NativeBasisDual.lean)
  separates the initial table condition from the additional projective
  test. [CenteredTable.solution](NativeBasisDual.lean) returns the
  supported propositions, both channels and their arithmetic. On the
  compact branch it also identifies the orbits of actions preserving
  the entire table. [supported_basis](NativeBasisSolution.lean) attaches
  the [report](NativeBasisReport.lean) to each accepted level and
  recovers the initial conditions in the other direction.

The signed table itself must agree with its recomputation. Its symmetry
group alone does not identify all of its labels. The supported report
records implications with their premises. In particular, membership
does not prove the column criterion from `Three`. Full graph closure
suffices for the column test, and the converse is left open.

## What the checks establish

The [dependency audit](boundary.json) checks 71 direct proofs over
939 declarations without `Nat`, `Int`, `List`, the earlier `Three` or
the Gaussian codes. The path to `Basis.bootstrap` contains 719
declarations. It avoids both kinds of limit test. The path to
`ProjectiveTable.bootstrap` contains 730 and also avoids those tests.
The 22 definition roots in the two smaller replays are checked
separately. All 252 public theorem roots together cover every one of the
268 explicit theorems, including 16 private ones.

The four replays start with no imports in the replay environment and
trust level zero. This leaves Lean's kernel, inductive rules, universes,
equality and logic in place. The results do not establish that bare
relational invariance forces the geometric conditions, the column test
or the coverage and closure tests. Existence and uniqueness of the full
complex compact dual from that premise remain open. Exact recovery on a
given carrier and uniqueness of constrained completions are narrower
results.
