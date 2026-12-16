# What preserving a single contact can force

Let \(Q\) be the projective contact relation. A scalar is a point on
the distinguished line through the unit \(e\). The notation \(x^*\),
\(x+y\) and \(xy\) abbreviates relations constructed on that line in the
[preceding development](../work-native-symmetry-generation/symmetry-generation.md).
Write \(N(x)=x^*x\). For two axial points, contact is the condition
\(xy^*=-1\). The signed kernel \(K\), its recovered contact relation
\(Q\), and the group of transformations preserving the table are
different objects throughout.

## A concrete test

Take a pair of opposite generators \(j,k\) in contact. In ordinary
complex notation one can picture \(j=i\), \(k=-i\). As a first
observation, emit \(j\) at every count. Allow any proposed output
compatible with all the geometric neighborhoods defined below.

The [single contact test](NativeContinuityProbe.lean) says that each such
output remains in contact with \(k\). It is a statement about *all*
compatible outputs. Checking the original entry \(Q(j,k)\) alone
would miss the question of uniqueness.

Suppose \(d\) has squared norm bounded by every positive rational
tolerance. Then \(j+d\) fits every observation of that constant graph.
Contact with \(k\) forces \(j+d=j\), since \(k\) has only one neighbor
on this scalar line. Cancellation gives \(d=0\). This proves the
[separation condition](NativeContinuityBounds.lean) from the constant
contact test. Conversely, stability of contact for all compatible
outputs includes this test, using the constant graph at \(k\) as the
second input.

[probe_iff and stable_iff](NativeContinuityStable.lean) prove that the
same test controls all simultaneous observations of contact, conjugation,
inverse, addition, subtraction and multiplication. The forward implication
uses the estimates below. This is a conditional preservation theorem.
An observation may still lack an output.

## How a generator is obtained

The mirror acts on scalar points by exchanging the arguments of the
incidence probes. Consider a moved point \(x\) with reflection \(z=x^*\).
Match its displacement \(d=x-z\) with a fixed scalar \(y=y^*\)
satisfying \(N(y)=N(d)\). The nonzero displacement has \(d^*=-d\).
Consequently the unique quotient \(j\) solving \(yj=d\) satisfies
\(j^*=-j\) and \(N(j)=1\). Thus \(j^2=-1\).

[skew_quotient](NativeContinuitySkew.lean) gives a turning for that
match, and [generator_iff](NativeContinuitySource.lean) proves the
converse. Reversing orientation preserves exactly the same printed
graphs, with unchanged samples and endpoints. The [proof](NativeContinuityOrient.lean)
substitutes a mate expression for the imaginary symbol. It does not
assume two source programs are identical.

The existence of a moved point and a fixed scalar matching its
displacement is a genuine geometric condition. In the final criterion
it enters through the availability of an observation realizing at
least one side of the unit's axial contact.

## From observations to a common point

A source is a graph on the internally counted marks, printed using a
generated orientation. It has a point emitter and satisfies the earlier
fast comparison test. Liveness supplies an actual point at each mark.
No function choosing representatives from arbitrary existential
propositions is assumed.

At each mark \(n\), use the reciprocal successor radius
\(a=1/(n+1)\). This is a bound on **squared** size. For the sample \(u\)
at that mark a candidate \(x\) passes if there is a point \(v\) with

\[
 N(u-v)\leq a,\qquad N(v-x)\leq a .
\]

Here \(b\leq a\) means the remainder \(a-b\) is represented by a
squared norm. There is no assumed total scalar order. The definition
also admits equality of points directly. The intermediate point may
depend on the mark and the observed sample.

[intersection_iff](NativeContinuityIntersection.lean) proves that passing
every such test is equivalent to the earlier endpoint condition on a
live fast graph. A late sample supplies the intermediate point in the
forward construction from a limit. In the other direction,
[cofinality](NativeContinuityRadius.lean) lets one make three successive
displacements small enough for any requested positive tolerance. The
tests themselves use no endpoint predicate or externally numbered sequence.

## Deriving the closure law

The norm parallelogram identity gives
\(N(a+b)\leq 2(N(a)+N(b))\).
Norms multiply. [Signed ratios](NativeContinuitySigned.lean) and the
[expression induction](NativeContinuityExpr.lean) show that every
printed scalar term has finite squared size. For a limiting value, a
single sample from the unit tail gives a finite bound. The product
estimate uses

\[
 uv-xy=(u-x)y+u(v-y).
\]

A unit neighborhood bounds \(u\). The two error terms can now use
separate, internally constructed positive tolerances. Adding the first
marks of two tails gives a common tail without selecting a maximum or
assuming an external ordering. Conjugation and unit-fixing incidence
relabelings preserve the balls.

These estimates, together with separation, force the same answer for
two graphs that share a sample at each mark and have candidate limits.
Thus if the six simultaneous readings satisfy

\[
 t=(p(c))^*,\qquad d=bt,\qquad z=a+d
\]

at every marked sample, these relations hold at their endpoints.
[pass_slice](NativeContinuitySlice.lean) proves this for any incidence
relabeling \(p\) fixing the unit. No closure or completion of the graphs
is an input to that theorem. The comparison itself supplies the samples.
[pass_inverse](NativeContinuityGraph.lean) proves that simultaneous
inverse pairs with finite endpoints still have nonzero inverse endpoints.

For a mobile plane with a turning, the earlier selected limit package
is now equivalent to the two conditions that every live fast printed
graph has an endpoint and no nonzero scalar is smaller in squared size
than every positive rational bound. Separation can equivalently be tested
by uniqueness for the constant zero graph. The version without a supplied
point emitter has the same closure argument, with a stronger existence
requirement.

## Returning to the full state

[Reproducing](NativeContinuityReturn.lean) is a predicate on \(K\) alone.
It looks for marks and a sign satisfying the preceding plane and
calibration tests on the relation recovered from \(K\), together with
two new conditions.

* **Cover** requires at least one endpoint of each axial contact to be
  a common point of a source. Applying it to the antipode and the unit
  gives an actual source, hence a generator.
* **Settled** requires, for every source and each axial probe, a compatible
  point whose response agrees with that of every other compatible point.
  The point is allowed to depend on the probe. Axial separation proves
  that there is one point for the entire row.

[feedback_iff](NativeContinuityFeedback.lean) splits the second condition
into existence of a common point for each source and preservation of
incidence on common points. Given the contacting generators, the latter
can be replaced by the single constant test. The resulting criterion is
equivalent to the previous verified table. It is an exact characterization
under the standing hypotheses.

[Reproducing.solution](NativeContinuityDual.lean) yields two opposite
admissible orientations. Each supports the previous level construction.
The same conclusion holds on the contact relation read independently
from quadrance or spread. Both signed reconstructions pass the new
criterion. The [membership comparison](NativeContinuitySolution.lean)
retains the same accepted points and recovers the earlier inputs from
the first run.

## Open boundary

The plane and calibration conditions, realization of axial contacts,
existence of common points and the constant contact test have not been
derived from primitive symmetry reproduction alone. The construction
does not establish a preferred orientation, an unconditional unique
complex model or elimination of the ambient proof calculus. All these
scope limits are separate from the empty Lean axiom inventories.
