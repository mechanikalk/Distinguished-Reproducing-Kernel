# Does one exchange identify the central order?

It identifies a simple zero of the finite trace. **It cannot by itself identify the global central order.** A finite family of rational points and an infinite one both pass the same normalized chord test. The test fixes a reference, even when it sees no infinite direction from the chosen seed.

The [joint theorem](BYReturn.lean#L26) investigates what survives a change in the original anchor distance. In ordinary coordinates the resulting family is
$$
E_d\colon Y^2=X^3+d^3,\qquad d=1,2,3,\ldots.
$$
These are positive integral quadratic twists of $Y^2=X^3+1$, with repetitions up to rational isomorphism when parameters differ by a rational square. We make no claim that this family exhausts elliptic curves. The datum supplies the original comparison, the scale change and what follows from it. Varying the anchor over positive counts is the question asked here.

## The shortest comparison

| Reading | $d=1$ | $d=2$ |
| --- | --- | --- |
| Anchor | $(-1,0)$ | $(-2,0)$ |
| Two points on its chord of slope one | $(0,1),(2,3)$ | $(2,4),(1,3)$ |
| Abscissas after dividing by $u=d/2$ | $0,4$ | $2,1$ |
| Equal measured changes per normalized distance | $(1-s)/2=(9-s)/6$ | $(1-s)/4=(-s)/3$ |
| Forced reference and common value | $s=-3,\ v=2$ | $s=-3,\ v=1$ |
| Repeated lines starting from the first point | Exactly the two ordinates over zero | Escapes every finite list of rational abscissas |
| Projective count at two | $3$ | $3$ |
| Order of the finite trace $3+s$ | $1$ | $1$ |
| Global central order, in ordinary mathematics | [Zero](ORDER.md) | [One](../bsd-product/ORDER.md) |

For the left column, [the tangent calculation](BYFinite.lean) gives a third abscissa over zero exactly when the output has zero abscissa, provided both inputs lie over zero. Both ordinates can be reached. [The example](BYExample.lean) proves the full closure statement and the exchange test, including arbitrary live diagonal shifts. The second point of the chord lies outside the closure. This proves finiteness of **this seed's** family. It does not classify all rational points of $E_1$. The right column uses [the earlier generation theorem](../bsd-height/BHOne.lean) and [exchange theorem](../bsd-local/BQExchange.lean).

## How the same graph reads the family

Set $X=ux$, with $2u=d$, and write $r=x+2$. The [normalization](BYChord.lean) is unique on rational rows. For the original prime graph the measured trace at the abscissa is $T(x)=3+(x-1)^2$. The [pullback](BYScale.lean) gives
$$
Y^2=X^3+d^3\quad\Longleftrightarrow\quad Y^2=u^3rT(x).
$$
This includes the anchor. When $r\ne0$, the line through the anchor has $Y=mur$, hence $r v=T(x)$ with $uv=m^2$. [The reverse direction](BYMeet.lean) constructs the point from this relation.

One can first look for a second abscissa without using a point of any curve. [The trace calculation](BYPartner.lean) forces a partner with distance $t$ such that $rt=12$ and $tv=T(y)$, for $y=t-2$. The [old separation result](../bsd-points/BPSquare.lean) rules out equal rational distances. [The line proof](BYTurn.lean) then supplies an actual second rational point of the same member with the same slope.

[Compare two distinct points](BYFit.lean) on any such chord. The unknown change common to both abscissas cancels. Equality of the two normalized measurements with ratio $v$ holds exactly when $3+s=0$ and $uv=m^2$. The proof works for every realization of the original order. Thus the ratio carries scale information that disappears if one retains only the position of the zero.

There is a witness for every count abscissa $x$. [The construction](BYTurn.lean) takes $u=x^3+8$, $d=2u$, $m=T(x)$. It gives the point $(ux,u^2)$ and hence the second point. This varies $d$ with $x$. It does not assert the existence of a live rational point on each prescribed member.

## What changes in the prime readings?

* [The anchor](BYAnchor.lean) gives a residue $k$ of $-d$. Only the blank ordinate occurs there. [Counting fibres](BYBound.lean) therefore gives $1\le A_p\le 2p-1$ for every prime, where $A_p$ counts affine pairs.
* [The linear terms](BYCritical.lean) vanish together precisely at two, three and the prime divisors of $d$. [Scanning at two](BYTwo.lean) gives two affine hits for every count constant, even before specializing to cubes. Changing parity moves the hits to the other two cells.
* [Each prime reading](BYPrime.lean) calibrates the same columns to $1+p-N_p$, where $N_p=A_p+1$. [The coefficient theorem](BYCounts.lean) proves that the product of full powers and the single-prime recurrence agree at every positive index. The two definitions are unchanged. The proofs now need only a decision for criticality at each prime, allowing that set to vary.
* We keep the [omission convention](../bsd-product/README.md) for the critical reductions of the displayed equation. It gives $|a_m|\le m$ and $a_m=0$ when $m$ and $6d$ have a common prime divisor. At the shared zero the raw column still gives $-2$ at index four, whereas the product gives zero. An integral equation can be nonminimal. Omitting its singular reductions need not reproduce the full L-function for arbitrary $d$.

## Scope

The [paper](https://zenodo.org/records/20807682) asks for the arithmetic rank and analytic order of one and the same curve. The exchange, rational generation and prime measurements above share the same curve parameter. The equalities for the finite trace do not select an order-preserving identification for all members. A proposed identification must explain why the direction generated at $d=1$ disappears while the direction generated at $d=2$ survives. [The classical comparison](ORDER.md) isolates the analytic difference. [The arithmetic comparison](RANK.md) derives both ranks using the second cubic determined by the sum and difference of the two distances. A formal internal correspondence for arbitrary rank remains open.

## Verification

[The checker](check_twists.py) pins the [product proof](../verification/bsd-product/summary.json). It checks the independence of the chord, trace, point scan and finite closure calculations, and tests that the public result includes each comparison. [The closed witness](BYModel.lean) instantiates the general theorem.

~~~sh
python3 -B bsd-twists/check_twists.py --replay
python3 -B bsd-twists/check_twists.py --inventory
python3 -B bsd-twists/test_twists.py
~~~

The [fresh replay](../verification/bsd-twists/replay.txt#L2751) compiled 589 modules including 21 in this package. All 35 new theorems and six definitions reported no axioms. The kernel checked the three binder domains against the original input and rejected a corrupted proof. The general theorem used 4,815 declarations including 3,893 theorems independently of Lean natural numbers and the field model. The [inventory with the closed witness](../verification/bsd-twists/summary.json) covers 8,067 declarations and 6,334 theorem statements. The 82 inherited host declarations and 14 project primitives remain.

The guard discarded an incremental compilation of BYCritical. During the full run it discarded and successfully repeated HTAction, HNMeasured, HQArea, BQHits and BXMultiply. The inventory comparison, [13 tests](test_twists.py) and 333 earlier tests passed. The coordinate checks include the two residue exclusions used in the ordinary rank argument. They do not certify the external descent or analytic theorems.
