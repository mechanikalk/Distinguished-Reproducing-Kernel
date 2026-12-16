# Which information selects the arithmetic?

Let $A(x,y,z)$ say that a single measurement graph gives label $z$ at
the pair $(x,y)$. Suppose it is the complete compact quadrance graph or
the complete compact spread graph on a plane satisfying the
[joint comparison tests](../work-native-factors/factors.md). Its kind,
origin, unit and transverse direction are initially hidden from the
reader. This is a mathematical reconstruction by relations. It does not
require a finite enumeration of the plane.

## One identified contact suffices

Suppose $r,s$ are known to be incident. Compare two entries.

| Pair | Quadrance graph | Spread graph |
|---|---|---|
| $(r,r)$ | $o$ | $e$ |
| $(r,s)$ | $e$ | $o$ |

Here $o$ is the zero point and $e$ the unit point. The
[endpoint proof](NativeContactSample.lean) establishes each reading,
including both converses for contact. For example, if spread is zero
then the cross product of the two row factors vanishes. If both factors
were nonzero their product would be nonzero. Either vanishing factor
implies incidence by symmetry. The ordered balance used in this step
does not require scalar commutation.

Consequently, for either measurement the following relation recovers
every contact.

$$
C(x,y) \\iff \\exists z,\\ A(r,s,z)\\land A(x,y,z).
$$

The two labels in the table above are distinguishable from $C$ alone.
The zero point has an empty row in $C$ and the unit point has an active
row. [cut_marks](NativeContactCut.lean) proves these identifications.
Any two admissible presentations of the same graph sharing one contact
must therefore agree on *all* contacts, the origin and the unit.
The transverse direction may vary.

[CutRead](NativeContactRead.lean) ranges over all presentations of this
recovered incidence with the detected unit. [cut_arithmetic](NativeContactArithmetic.lean)
proves that they yield the same operation graphs. The proof recovers
addition, subtraction, multiplication, generated powers, AND and OR on
the two scalar bits, and a unique two-sided multiplicative inverse
for each nonzero scalar. It also returns both compact readings and the
opposite readings on their geometric domain.
The [factor proof](../work-native-factors/factors.md) explains how the
graphs arise from shifts and scales.

## How a solution finds a contact

Call a label *missing on a row* if it occurs at least once in the table
and there is an entire row on which it never occurs. The contact label
has this property. It occurs at a contact and is absent from the origin
row. The question is whether another label can also have this property.

[missing_exact](NativeContactOverlap.lean) gives a sharp criterion.
Under the plane and graph hypotheses, all such labels agree exactly
when taking every cell with such a label gives the true incidence.
[one_decoder](NativeContactOne.lean) then recovers the operation graphs
by collecting outputs over all detected contact pairs. The construction
has no supplied pair, mark or choice of measurement kind.

[The solution proof](NativeContactSolution.lean) obtains the criterion
from the full returned table. It uses the earlier identification theorem
after commutation has been established. This ordering matters. With a
known contact, the arithmetic works before commutation. Without a known
contact, the proof of the selection criterion currently uses stronger
information from the solution. The criterion under the weaker geometric
hypotheses alone is open.

The [report](NativeContactReport.lean) enters the supported levels with
these conditions explicit. The result gives uniqueness relative to one
measurement graph in the solution. It does not select a unique graph
among unrelated candidates or prove that bare symmetry reproduction
forces the projective construction.
