# What can one starting point generate?

Keep the anchor $(-d,0)$ on $E_d\colon Y^2=X^3+d^3$. Can one more rational point generate every other one by taking chords and tangents? In the [previous example](../bsd-height/README.md) at $d=2$, the point $(2,4)$ suffices. [bn_return](BNReturn.lean) now gives **two points that defeat every choice of that extra point** at $d=217$.

Both curves use the same unit, turn, prime graph, reference and two shifts. [BNCompare](BNCompare.lean) proves the following comparison on every realization of the graph. The reference $s=-3$ exists on each one.

| Reading at this reference | $d=2$ | $d=217$ |
| --- | --- | --- |
| Order of the finite trace $3+s$ | 1 | 1 |
| Order of the area of the two repeated changes | 2 | 2 |
| Two area scans with distances passing the test below | Impossible | Always possible |
| Can the anchor and one other point generate all rational points? | Yes | No |
| Rank and central order in ordinary mathematics, outside Lean | [1 and 1](../bsd-product/ORDER.md) | [2 and 2](ORDER.md) |

**The two finite orders together still lose a distinction.** Even reading both orders at once cannot select the global order uniformly. The scans with their distances retain a difference that has consequences for generation. The theorem leaves open whether two points and the anchor suffice at 217.

[The short identification](IDENTIFICATION.md) shows how, in ordinary mathematics, the two existing cubics determine the arithmetic rank together, and why the omitted local factors cannot change the central order. It isolates one equality between these readings that still requires proof.

## Which part comes from the datum?

The [paper](https://zenodo.org/records/20807682) asks for arithmetic and analytic readings of a common object. The [complexity work on forgetting a measurement](../bsd/README.md#what-survives-a-repeated-reading) suggests testing how much the reference retains. We use the RH prime columns, the [existing change of area](../bsd-lines/BJChange.lean), [rational rows](../number-theory/CountField.lean) and the [existing line rule](../bsd-height/BHReach.lean). The paper and the separate complexity worktree supply no premises.

The question we chose is whether two scans on the [moving family](../bsd-reflect/README.md) can require different starting points. We use the product of distances already forced on a line. We chose to test six, the sum of the two copies of three, for an example. The datum supplies the relationships used to answer those questions. We make no uniqueness claim for the questions, the example or the family.

[BNResult](BNReturn.lean) keeps [BRResult](../bsd-reflect/BRReturn.lean). For every diagonal unit, [polar_select](../polarization/RHPolarSelection.lean#L46) supplies a solution and the arithmetic criteria. For each turn we obtain $1+i$ of norm two, the rows for $3,4,6,12$, and for **every positive count** $d$ the cube $c=d^3$, anchor abscissa $W=-d$ and scale $u=d/2$. The result applies to every representative satisfying these relations. Equality of values means agreement of rows. The solution supplies [BYFamily](../bsd-twists/BYFamily.lean), including uniqueness of the scale and the coefficient rule with primes dividing $6d$ omitted, and [BNFamily](BNFamily.lean) on the same member. The proof records the result only after deriving it. [bn_model](BNModel.lean) applies the general theorem to the existing closed field model for nonvacuity.

## Two readings with a common reference

Write $R=X+d$ for distance in the curve's own units. With $X=ux$ this is $u(x+2)$. The [moving scan](../bsd-reflect/BRPair.lean) compares changes of area at two normalized abscissas with distance product twelve. It asks that the common quotient times $u$ have a rational square root.

Call a row $A$ accepted when $A$ or $3A$ is a rational square. For nonzero distances $R,T$, test whether **none of** $R,T,RT$ is accepted. This test is [BNDistinct](BNRead.lean). It rules out getting the second reading merely by a square rescaling or by exchanging the two points on an anchor chord. The reason for the factor three is the diagonal calculation below.

* [BNAreas](BNRead.lean) asks for two moving scans with such distances. It contains no curve point, line closure or order predicate.
* [BNPoints](BNRead.lean) asks for two rational points having such distances. It contains no graph, order or generation predicate.
* [BNSeparate](BNSeparate.lean) asks about generation alone. For **each** proposed seed there must be a family closed under the line rule that contains the seed and anchor and fails to contain both target points. This statement contains no square test, scan or trace.

For any realized graph, aligned reference and two nonzero aligned shifts, [bn_areas](BNRead.lean) gives
$$
\text{BNAreas}\quad\Longleftrightarrow\quad
\text{simple finite trace zero}\ \land\ \text{BNPoints}.
$$
The two shifts may be equal. [bn_read](BNRead.lean) proves the equivalence first at each individual nonzero distance, using [br_scan](../bsd-reflect/BRScan.lean) and [br_move](../bsd-reflect/BRMove.lean). The same $R$ occurs on both sides. In particular the proof supplies the partner in a scan. The two readings share the distance test. The independent geometric consequence is that **every** point pair passing it satisfies BNSeparate.

## Why the line rule preserves the obstruction

Let the two points be $(x,U),(y,V)$ and the third abscissa be $z$. Put $r=x-W$, $s=y-W$, $t=z-W$. With the line written $Y=m(X-W)+b$, the rule gives $x+y+z=m^2$. For repeated contact use $2mU=3x^2$. [bn_third](BNThird.lean) covers both cases, including arbitrary representatives. Either ordinate on the curve at the third abscissa is allowed.

Set $F(x,y)=x^2+xy+y^2$. Subtraction of the two point equations or repeated contact gives [the first equality](BNPolar.lean). Changing the second input from $W$ to $y$ gives [the second](BNGap.lean).
$$
m(U+V)=F(x,y),\qquad F(x,W)+s m^2=F(x,y)+st.
$$
Use $U=mr+b$, $V=ms+b$ and cancel $s m^2$. This leaves
$$
F(x,W)=m^2r+2mb+st,\qquad r F(x,W)=U^2.
$$
Consequently [the product](BNLine.lean) is $rst=b^2$. When $r=0$ that identity loses the other distances. The preceding equality still gives $st=F(W,W)=3W^2$, since $b=0$. This explains the role of three in the test. [bn_closed](BNClosed.lean) handles the anchor in either input. [bn_offset](BNOffset.lean) lets the earlier generation rule use its original line reference.

Start with rational squares. If multiplication by an accepted nonzero rational preserves and reflects acceptance, [bn_lift](BNLift.lean) shows that allowing one more nonzero rational factor $g$ preserves that property. The enlarged test accepts $a$ if the earlier one accepts $a$ or $ga$. Apply this first with three, then with the distance of the proposed seed, using one for a zero distance. The product calculation makes the resulting family closed under lines.

If two previously excluded distances could both enter with this one seed, then $gR$ and $gT$ would both pass the earlier test. Cancel the square $g^2$ in their product. [bn_single](BNSeparate.lean) shows that $RT$ already passed, contrary to the third exclusion. This constructs the separating family for **any** seed. No elliptic group or quotient space is used.

## How the two points arise

At $l=6$, put $g=l+1$, $h=(l-1)l+1$. Then $d=gh=l^3+1=217$. This gives [the point](BNSecond.lean) $(ld,d^2)$. For the other point use $h-l=5^2$ and [the same form as in the line calculation](BNSix.lean),
$$
F(h,l)=7\cdot13^2,\qquad d^3-(lg)^3=g^3(h-l)F(h,l)=(7^2\cdot5\cdot13)^2.
$$
Thus [bn_witness](BNWitness.lean) obtains ordinates over $-42$ and $1302$. One choice in ordinary coordinates is $3185$ and $47089$. The signs play no role.

| Quantity | Value | After removing a rational square |
| --- | --- | --- |
| $R$ | $175$ | $7$ |
| $T$ | $1519$ | $31$ |
| $RT$ | $217\cdot35^2$ | $217$ |

[bn_bounds](BNBounds.lean) puts the last column strictly between consecutive squares starting at $2^2,5^2,14^2$ respectively. A count with a rational square root has a count root. None of the three is divisible by three. If three times any one were a square, its root would be divisible by three, giving a contradiction. [bn_reduce](BNReduce.lean) transfers the three exclusions to the actual distances. At $d=2$ the [existing generation theorem](../bsd-height/README.md) rules out any such pair. This proves both outcomes on the same graph.

## Scope of the identification

[The ordinary calculation](ORDER.md) gives rank two and central order two for $d=217$. It uses the two distance images on the original and [companion](../bsd-companion/README.md) cubics, plus modularity, central vanishing for a curve with complex multiplication and bounds on the series from the point counts. [The exact arithmetic](check_217.py) is separate from the Lean proof.

There is a converse worth testing. Must rank two always give a pair passing this test? At [37](THIRTY-SEVEN.md), the two cubics contribute one direction each in ordinary coordinates. The original distance test alone misses the pair. This is a concrete reason to keep both cubics.

The order predicates in Lean refer to **finite** changes of the same columns. The first missing implication is how the rational directions seen across the two cubics select a global vanishing order from the full coefficient sequence. A uniform identification must account for information lost on either cubic and for the local factors of the actual curve. Equality of the reference or of the first two finite orders cannot do that. The general [BSD rank conjecture](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf) and the leading coefficient formula remain open here.

## Verification

Run from the project root.

~~~sh
python3 -B bsd-directions/check_directions.py --replay
python3 -B bsd-directions/check_directions.py --inventory
python3 -B bsd-directions/test_directions.py -v
python3 -B bsd-directions/check_217.py
~~~

All 26 new modules built separately. Lean reported no axioms for the 37 theorems and 13 definitions. The [fresh replay](../verification/bsd-directions/replay.txt#L2955) built 662 modules, checked all three binder domains against the locked input of [polar_select](../polarization/RHPolarSelection.lean#L46), and rejected a corrupted proof of [bn_return](BNReturn.lean#L55). Its general proof covers 4,952 declarations including 3,993 theorems without Lean natural numbers or the field model. Including [the closed example](BNModel.lean#L20), the empty kernel replay checked 8,204 declarations and 6,434 theorem statements. The [inventory](../verification/bsd-directions/summary.json) lists 82 inherited host declarations and 14 project primitives. Eliminating these dependencies remains open.

The shared guard discarded and retried BNExclude in the separate build. It discarded and retried HNCopy, BXAttach, BXAdvance, BYCritical, BZModel and BRModel during replay. Each retry succeeded.

The inventory comparison and all [13 tests](test_directions.py) passed. Eight test the readings or [ordinary calculations](../verification/bsd-directions/ordinary.txt) with exact arithmetic. Five check the saved evidence, including rejection of added premises, changed supplier statements, missing conclusions and definitions that use the answer they should recover. The 373 preceding tests also passed, including the datum lock and thermodynamics checks.
