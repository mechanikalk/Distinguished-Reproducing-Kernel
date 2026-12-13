# From projective comparisons to arithmetic and back

## What one measurement can tell us

Write \(Q\) for the underlying incidence relation and \(e\) for its unit point.
The [projective formulas](../work-native-projective-closure/NativeSeedMetric.lean)
obtain a pairing, conjugation and normalized measurements from the marked
incidence. In ordinary scalar notation write
\(N(u)=\bar u u\), \(H_\pm(x,y)=1\pm\langle x,y\rangle\). Then

\[
 t_\pm(x,y)=\frac{N(H_\pm(x,y))}{H_\pm(x,x)H_\pm(y,y)},
 \qquad q_\pm(x,y)=1-t_\pm(x,y).
\]

Lean represents these as relations and requires an actual inverse for
the denominator. In this note \(t\) is the project's point-line spread
and \(q\) the complementary quadrance. The decoding result uses the compact
plus sign. The other sign retains its denominator restriction.

Suppose we receive a single full table \(A(x,y,a)\). Each label \(a\)
is itself a point. We have no tag telling us whether the observations are
\(q\) or \(t\). [Missing and Contact](NativeFlowChannel.lean) use the whole
table to test

\[
 M(a) \iff (\exists x,y\ A(x,y,a))\ \land\
                 (\exists r\ \forall s\ \neg A(r,s,a)), \qquad
 C(x,y) \iff \exists a\ A(x,y,a)\land M(a).
\]

For a full compact channel under the joint tests and norm closure, Lean proves
\(C(x,y)\leftrightarrow Q(x,y)\). The recovered zero is the unique point with
an empty contact row. The diagonal and missing labels give the two distinguished
points. The one with a nonempty contact row is the unit.

| Table | Diagonal label | Attained label missing from a row | Contact |
| --- | --- | --- | --- |
| Quadrance | \(0\) | \(1\) | \(q=1\) |
| Spread | \(1\) | \(0\) | \(t=0\) |

For intuition, restrict the usual compact formula to the three axial points
\(0,1,-1\). Quadrance at \((0,1)\) and \((0,-1)\) is \(1/2\).
At \((1,-1)\) it is \(1\), since \(1+1\cdot(-1)=0\). The row at zero
omits \(1\). Complementing these entries gives the spread example.
This small example illustrates the labels. An arbitrary finite restriction
can introduce extra omissions and need not pass the geometric checks.

## Why no other attained value can go missing

The work in [axis_gap](NativeFlowGap.lean) and [axis_row](NativeFlowRow.lean)
uses the earlier joint tests, called `Three`, together with `ReachedStep`.
The latter requires that \(1+N(x)\) be represented as a norm for each
reached axial \(x\). The [earlier reduction](../work-native-projective-closure/NativeSeedPositiveStep.lean)
extends this to closure under sums of represented norms. It uses the
reciprocal partner when the reached endpoint lies on the opposite side.

1. [Move the first point to the axis](NativeFlowOrbit.lean) by a relation
   preserving the pairing. The same action carries the second point and the
   measurement. Write the moved points as \((x,0)\) and \((b,c)\).
2. Put \(D=(1+N(x))(1+N(b)+N(c))\) and \(a=N(1+x\bar b)\). The exact identity
   \[
       D-a=N(x-b)+(1+N(x))N(c)
   \]
   expresses the residual as a represented norm. When the pair is
   nonincident, \(a\ne0\). Division by \(a\) yields a represented norm \(w\)
   satisfying \((1+w)t=1\).
3. For any target axis row \((r,0)\), take \((r,z)\) with
   \(N(z)=(1+N(r))w\). The numerator is \((1+N(r))^2\), the denominator
   \((1+N(r))^2(1+w)\). This gives the same \(t\) and \(q\). Move back by
   surjectivity of the action on rows.

Thus [repeatable](NativeFlowRange.lean) places every nonincident reading in
every row. An incident reading occurs somewhere and is absent from the
origin row. [decode](NativeFlowRead.lean) proves both directions and
identifies the channel. The row actions need no global choice of
representatives.

## A separate route from partial observations

[Fragment](NativeFlowFragment.lean) checks three conditions on \(A\).

* The decoded \(C\) admits a frame satisfying [Geometric](../work-native-projective-closure/NativeSeedGeometric.lean).
  This includes the incidence, movement, reflection, exchange and no-box tests.
* At least one diagonal observation is present.
* All entries satisfy one common projective formula on that geometry, either
  compact quadrance or compact spread. This implication only constrains entries
  actually present.

These are substantive consistency conditions. If \(C(x,x)\) held, its
witness would include a recorded measurement at \((x,x)\), whose denominator
requires \(\neg C(x,x)\). This proves the absence of loops for the decoded
geometry. The reference diagonal and the occurrence of a contact then
identify the unit. The full paired table `Rebuild` is defined uniquely at
each pair. It extends the given observations in the identified channel and
returns the same incidence. [Fragment.unique](NativeFlowCompletion.lean)
proves that any accepted extension preserving those contacts gives exactly
the same paired table.

[bootstrap](NativeFlowArithmetic.lean) derives \(+,-,\times\), powers on
marked indices, Boolean conjunction and disjunction on the two idempotents,
and the two-sided inverse laws on nonzero scalars. The unit is determined
inside `Evaluate` and `Invert`. The proofs of these results from `Admitted`
avoid native natural numbers, integers and lists. The actual projective
operations and laws come from the [preceding arithmetic construction](../work-native-projective-closure/NativeSeedArithmetic.lean).
Orders of iteration are points in the least closure of the origin under
unit steps. The measurements and arithmetic are read on the same carrier.

## The remaining limit question

A finite expression can have a unique point value in `Prop` while Lean
still lacks a function interpreting all expressions simultaneously. Two
sufficient routes now yield `ReachedStep` under `Three`.

* [TableLimits](NativeFlowSlice.lean) requires a limit for every rapid
  relation of finite drawings, and closure of six simultaneous readings of
  a common probe under relabelings fixing the unit. [TableLimits.graph](NativeFlowSlice.lean)
  derives closure of the addition, multiplication and conjugation graphs
  using only the reciprocal panel. Under `Three`, the converse and
  [equivalence to code-stream closure](NativeFlowBridge.lean) hold.
  [Printed](NativeFlowIndex.lean) allows arbitrary state types and readouts.
  It imposes no computability restriction. Index comparisons use marked
  points, and [tolerances](NativeFlowTolerance.lean) use represented
  differences and positive ratios. The translations to native codes in the
  comparison proofs still use `Nat` and `Int`.
* [Sample](NativeFlowSampleBase.lean) asks only for representatives of a
  reindexed rapid sequence, with \(n\le s(n)\). Composing reindexings
  synchronizes finitely many such sequences. [sample_reached](NativeFlowSample.lean)
  uses the original point-limit tests on the synchronized samples.
  The simultaneous interpreter suffices for both routes. No converse
  from either route to that interpreter is claimed.

In both arguments, changing the precision of the input bounds the squared
norm differences. A sum of earlier precision bounds handles a modulus that
need not be monotone. Each positive rational target at least one has a
pair of rational brackets with product exactly the target. Their
interleaving is rapid, so the two bracket sequences have a common limit.
Multiplication and conjugation pass to that limit.
[The square-root step](NativeFlowNorm.lean) gives
\(\bar y=y\) and \(y^2=1+N(x)\). This supplies `ReachedStep` and hence
compact denominator nonvanishing, triple definiteness and the
[compact table action results](NativeFlowReturn.lean).

## Which propositions return

[ClosedTable](NativeFlowDual.lean) strengthens the earlier initial row
equations with `TableLimits` at the same frame. It also requires an entry,
agreement on the output of constant rows and exact reproduction of the
ternary kernel from the table. [single_channel](NativeFlowDual.lean)
characterizes this strengthened test by one recognized compact channel
and its signed readout. Both signed kernels are recovered from incidence
and the unit. A pole distinguishes the reciprocal sign. The compact
measurement alone permits both signs.

[ClosedTable.solution](NativeFlowDual.lean) returns the supported family
and recovers the graph-limit test on reconstructed contacts. Under the
earlier `Three` alone, [supported_flows](NativeFlowSolution.lean) folds
the proved implications into each accepted level and obtains the initial
rows in the reverse direction. Membership preserves the premises of those
implications. It does not prove every premise.

## Proof boundary

The [audit](boundary.json) checks 190 public theorem roots, covering all
212 explicit theorems. The full replay submits 4,134 declarations to an
empty Lean kernel environment which generates 102 further recursors.
All 410 declarations owned by the new modules have empty axiom reports.
The direct path from `Ready` to `ReachedStep` and the proof of
`single_channel` avoid `Uniform`, the simultaneous interpreter and `Sample`.
The full supported report also records implications that mention them.

Still open are a derivation of the new closure or sampling condition from
the earlier constraints alone, the derivation of those constraints from bare
relational invariance, and uniqueness and existence of the full complex
model. This work supplies conditional recovery on a common carrier.
No theorem here eliminates Lean's logic, inductive rules or kernel. The
empty axiom lists concern the particular statements checked.

