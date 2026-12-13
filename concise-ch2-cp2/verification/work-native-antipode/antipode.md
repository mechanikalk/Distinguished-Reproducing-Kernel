# From whole-table symmetry to arithmetic

Let $A(x,y,z)$ mean that the comparison of $x$ with $y$ yields the label $z$.
All three entries belong to one carrier. Start with the whole graph of one
compact measurement. The reader has no contact, unit, origin, coordinate
system or choice between quadrance and spread as an input.

Correctness has two hypotheses. A presentation satisfies the
[joint factor tests](../work-native-factors/factors.md), and $A$ agrees
pointwise with one of its two compact measurement graphs. Those tests
require that zero contacts of the drawn comparison recover the incidence
relation, together with row, transport and column conditions. This gives
a route from projective geometry to measurements without supplying numerical
distance or angle operations. The reverse direction tests what information
survives when only one of the two measurement graphs is retained.

## 1. Recover opposite pairs from the whole graph

A transport relates every point to an image, reaches every target, and
preserves every label on every pair. The [centre test](NativeAntipodeCentre.lean)
selects the point each such transport relates to itself. A pair is opposite
when some transport exchanges it and all rows this transport fixes are
central. Fixing a row means its image has exactly the same readings against
all other points, including when representatives differ.

To prove these tests, one may use a contact *inside a proposed presentation*.
It makes every transport preserve incidence, hence the origin. The half-turn
is itself a transport and fixes only the origin up to row agreement. If a
transport exchanges $x,y$, the sum $x+y$ has a fixed row. For a transport
satisfying the test this forces $x+y=0$. Conversely the half-turn witnesses
the test for every such pair. The tests themselves quantify only over
relations on the observed graph. No group of transformations is supplied.

## 2. Find the contact label

For an opposite pair $x,-x$, let $n$ be its first point's self-pairing,
$h=1-n$ the compact cross factor and $d=1+n$ its diagonal factor. Write $q$
for quadrance and $t$ for the compact spread reading in this development.
The [ordered balance](NativeAntipodeBalance.lean) gives

$$
t d^2 = h^2,\qquad t+q=1.
$$

If $h$ vanishes, the pair is incident. Its label is absent from the
origin row because the origin has no contacts. Otherwise solve $h z=2x$
by a projective scaling. If $w$ is the self-pairing of $z$, then
$h w h=4n$ and $h^2+4n=d^2$. The factors $h,d$ commute with each other
by their special form. [Cancellation](NativeAntipodeSquare.lean) gives

$$
(1+w)h^2=d^2,\qquad t(1+w)=1.
$$

Thus the pair $(0,z)$ has the same two readings as $(x,-x)$.
[antipode_labels](NativeAntipodeRatio.lean) proves this without assuming
that arbitrary scalars commute. The calculation is a proof of the test,
so the reader can run the test before any scalar operation is available.

[Select an opposite pair](NativeAntipodeTest.lean) whose label never
occurs on the central row. The anchor derived from the factor tests
supplies such a pair in the proof. Every pair sharing its label is
incident, and all incident pairs share it. Existential quantification
over all qualifying pairs suffices. The two endpoint labels appear on
the diagonal and at contact in opposite order for the two projections.
The one with an active incidence row is the unit.

## 3. Calculate and return

[ReadAntipode](NativeAntipodeDecoder.lean) applies projective relations
directly to the detected incidence and unit. The definition has no search
over coordinate frames. For general compact factors $F$ the equations are

$$
t\,(F_{xx}F_{yy})=F_{xy}F_{yx},\qquad t+q=1.
$$

The order matters. The opposite sign uses its own domain, where the
denominator is invertible. The [factor construction](../work-native-factors/factors.md)
identifies the arithmetic operations independently through incidence,
shifts and scales. Multiplication reads two probes with a common second
argument. For $x$ nonzero, $y=xu$ gives $x+y=x(1+u)$. The zero case
uses the identity shift. Subtraction reverses addition. Powers arise
by closure under a successor step and multiplication. Idempotents give
the two bits, with AND represented by $xy$ and OR by $x+y-xy$.
Every nonzero scalar has a unique inverse valid on either side.

The diagonal identifies which graph to return. [projection_return and
projection_fold](NativeAntipodeReturn.lean) prove exact agreement with
the observed graph and stability of both projections under repeated
reading through either one. This is a fixed point statement for the
measurement operation on admissible graphs. The uniqueness theorem
compares presentations of one graph and leaves the transverse mark free.

## 4. What the stronger missing-label test means

The earlier test examines labels absent from *any* whole row.
Under the same hypotheses, [five conditions are equivalent](NativeAntipodeCriterion.lean).

* At most one occurring label is absent on some row.
* Every noncontact label occurs on every row.
* Reversing the arguments preserves the label.
* Scalar norms $a a^*$ commute pairwise.
* Each scalar norm commutes with every scalar.

[Orthogonal axes](NativeAntipodeNecessity.lean) detect commutation.
[The commutator argument](NativeAntipodeCentral.lean) promotes pairwise
commutation of norms to centrality. For the converse the
[gap calculation](NativeAntipodeGap.lean) represents the difference
between the two ordered products as a scalar norm. Dividing by the nonzero
cross product gives a norm $w$ with $t(1+w)=1$. A
[perpendicular displacement](NativeAntipodeAllRows.lean) realizes these
readings from any requested row. [Symmetry](NativeAntipodeSymmetric.lean)
gives the same criterion independently. Centrality of norms is weaker
as a stated condition than commutativity of arbitrary products.
The direct reader uses none of the five as an input.

## 5. What remains

[AntipodeState](NativeAntipodeState.lean) is equivalent to the prior datum.
The full solution supplies the stronger criterion, and the supported
levels carry the new conditional theorems. The two closed sign drawings
still have their corresponding coverage and settlement requirements.
Deriving geometric admissibility from a bare symmetry requirement,
excluding unrelated non-null solutions, and selecting the full complex
compact dual remain open. The null fixed point is not eliminated here.
No theorem converts the use of Lean's inference rules into an internal
proof of those rules. The axiom and replay reports certify the stated
conditional results.
