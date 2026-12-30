# What does the finite zero identify?

A simple identification works **at a specified abscissa**. The two area measurements, their distance product and a rational slope recover exactly an ordinate there together with the simple trace zero. This makes a distinction that the zero by itself loses. Allowing both rows to move reveals points missed by the original pair. Repeated tangents at some of these points already escape every finite list.

The [public theorem](BRReturn.lean) compares the tests in one solution of [the original datum](../polarization/RHPolarSelection.lean#L46). The three examples illustrate different implications. Write $E_d$ for $Y^2=X^3+d^3$ and $s$ for the squared displacement on the finite graph.

| Question | $d=1$ | $d=2$ | $d=7$ |
| --- | --- | --- | --- |
| Where is the simple trace zero? | $-3$ | $-3$ | $-3$ |
| Does the fixed pair admit a rational slope at this scale? | No | Yes | No |
| Point above the reflection $X=d$ | None | $(2,4)$ | None |
| Example found by varying the pair | $(0,1)$ | $(1,3)$ | $(21,98)$ |
| Repetition at that example | Stays over zero | Escapes every finite list | Escapes every finite list |

The first example uses the [previous finite closure](../bsd-twists/BYFinite.lean). The last two escape by the odd numerator argument below. The existence of other points when the fixed test fails matters. At seven even the **whole negative class** $-2x^2$ with $x\ne0$ on the [second cubic](../bsd-companion/README.md) is absent.

## Which choices went into the question?

The [paper](https://zenodo.org/records/20807682) suggests comparing two observations of one object. The [complexity work](../bsd/README.md#what-survives-a-repeated-reading) suggests testing what survives when a measurement is forgotten. The proof uses the existing RH prime graph for the turn and unit, the [change of area](../bsd-lines/BJChange.lean), and [rational rows](../number-theory/CountField.lean) obtained by clearing to signed counts. It imports no result from the paper or the complexity branch.

We ask about the [existing family](../bsd-twists/README.md) obtained by changing the anchor distance. The reflection, varying the abscissa, and reading parity at the prime two are questions we chose. The proof derives the consequences of these comparisons. It does not assert that the datum uniquely selects this family or a preferred curve.

## The short calculation

Write $u=d/2$, $X=ux$, $r=x+2$. Thus $ur=X+d$ is the distance from the anchor. At a second abscissa $y$ write $t=y+2$. The area after shifting the diagonal by a nonzero amount $a$ at squared displacement $z$ is
$$
D_a(z)=(2+z-a)(1-a)-z.
$$
The observed change per unit shift is
$$
\frac{D_a(s)-D_a((x-1)^2)}{a}=(x-1)^2-s.
$$
The two shifts can be chosen independently. Ask whether the two changes divided by their respective distances agree. Calling the common value $v$, this says
$$
v=r-6+\frac{9-s}{r}=t-6+\frac{9-s}{t}.
$$
For distinct rows the agreement forces $rt=9-s$. The [chord calculation](../bsd-companion/BZProduct.lean) already gives $rt=12$ independently. Keeping that relationship forces $s=-3$, the simple zero of the finite trace $3+s$. Equivalently $rv=3+(x-1)^2$ and $v=r+t-6$. [br_pair](BRPair.lean) proves this cancellation using the trace laws of the two columns.

The product is essential. For example $r=4,t=6$ give $v=4$ at $s=-15$. At scale $u=1$ even a rational slope $m=2$ is available. Yet $(2,8)$ fails the equation of $E_2$.

## Keeping the two original rows

At $x=2,y=1$ the distances are four and three. Agreement of $(1-s)/4$ and $-s/3$ determines $s=-3$ and $v=1$. [BRRead](BRRead.lean) also asks whether $uv=m^2$ for a proposed rational $m$. There is no curve point, order, generation or escape test in this definition.

At $X=d$, the same slope gives $Y=2dm$. The point equation reduces to $Y^2=2d^3$. The [fixed comparison](BRLaw.lean) holds for **every nonzero rational** $d$ and gives all of the following.

* A rational ordinate exists exactly when $d=2m^2$ for some rational $m$. [Doubling the ordinate](BRDual.lean) gives the equivalent point $(-d,2Y)$ on the second cubic. This is a statement at one abscissa.
* Whenever there is an ordinate, the point and the anchor generate every rational point by the [line rule](../bsd-height/BHReach.lean). Each single seed misses at least one of the two. The reflected point alone misses the anchor and escapes every finite list. At the simple zero the [test for its own closure](BRSide.lean) is the rational square test on the measured area difference at the normalized abscissa.
* Thus [BRMember](BRMember.lean) identifies the test with the simple order together with existence of such a generating pair **with its first point over $d$**. This restriction is essential.

For the generation step the rational slope already supplies the change of coordinates $(x,Y)\mapsto(m^2x,m^3Y)$ from $E_2$. The [incidence proof](BRScale.lean) checks both directions, including repeated contact. The [return through the tangent](BRLoop.lean) handles representatives of the same row. [Pulling back closed families](BRPull.lean) and [rescaling a finite list](BRList.lean) transfer the earlier generation and escape proofs. These curves are rationally isomorphic to the same example.

## Moving both rows

[BRScan](BRPair.lean) keeps the same observations and the distance product. The second row may vary. Given $X$ with $X+d\ne0$, the exact relationship is
$$
Y=m(X+d),\qquad Y^2=X^3+d^3
\quad\Longleftrightarrow\quad
m^2=u\,\frac{3+(x-1)^2}{x+2}.
$$
Here $m$ is rational. [br_scan](BRScan.lean) recovers the chord from the measured fit. Conversely the [partner theorem](../bsd-twists/BYTurn.lean) supplies a distinct second row on the same chord. Thus there is no premise that a second point has already been found.

For every positive count $d$ and every rational $X\ne-d$, [BRMove](BRMove.lean) chooses the normalized rows before varying the realized graph, displacement or two live shifts. For **every** proposed slope the test is equivalent to a simple zero and a point over $X$ with that slope. Forget the slope, and the test is equivalent to the simple zero and existence of a rational ordinate over $X$. In particular the abscissa cannot be dropped from the interpretation.

## What repeated contact adds

[BRVisit](BRStep.lean) starts from one point and uses the same point twice at every step. It has no parity or denominator condition. [br_run](BRRun.lean) works for $Y^2=X^3+c$ with **any whole constant** $c$, a live ordinate, and an abscissa that can be written with an odd numerator. The proof does not require a lowest-terms representative.

1. The contact slope satisfies $2mY=3X^2$. Put $Z=m^2-2X$ and $U=Y+m(Z-X)$. [The change in the two squares](BRTangent.lean) equals $(Z-X)(X^2+XZ+Z^2)$, so $(Z,U)$ is on the same cubic.
2. Write $bX=a$ with $a$ odd. The [existing growth lemma](../bsd-points/BPGrow.lean) gives $BZ=A$ with $A$ still odd and $B=bg$ for an even whole $g$. A [blank ordinate](BRLive.lean) would give $A^3+B^3c=0$, impossible by parity. Thus contact can be repeated.
3. Clear any proposed finite list by a nonzero count. [Descent on that count](BROutside.lean) gives a visited abscissa outside the list. At each step either the proposed multiplier fails or a factor of two can be removed. This gives an actual escaping point for each list.

At $d=7$, [the point calculation](BRSeed.lean) uses $3^3+1=4\cdot7$. The point $(21,98)$ has $x=6$, $r=8$, $t=3/2$, $y=-1/2$, $v=7/2$, $m=7/2$. [BRSeven](BRSeven.lean) gives a successful moving measurement and failure of the fixed one at the same zero for every allowed pair of shifts. The odd numerator gives escape. This is a counterexample to requiring a reflected point, or the particular negative class, for escape.

## What this says about BSD

[The two-scan comparison](../bsd-directions/README.md) uses the distances from this moving test. At 217 it supplies two points that cannot both be generated from the anchor and any one point. At two the anchor and one point suffice. Both examples have the same two finite orders. [The ordinary interpretation](../bsd-directions/IDENTIFICATION.md) explains why the companion cubic is also needed to read the full rank.

For an ordinary nonsingular elliptic curve, an infinite family obtained by repeated tangents from one point implies that the point has infinite order. Under the ordinary group interpretation the example at seven therefore gives at least one independent direction. This proof makes no upper rank claim for seven. It also gives no converse from failure of the parity condition.

The order in the theorem is the first nonzero coefficient of a **finite prime trace**. [The earlier examples](../bsd/IDENTIFICATION.md) show why an identification with the central order of the global $L$-function requires more information. A valid identification has to preserve independent rational directions and order of vanishing for the same curve. This remains open in Lean. The general [classical BSD rank equation](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf) and the leading coefficient formula do not follow here.

## Verification

Run these commands from the project root.

~~~sh
python3 -B bsd-reflect/check_reflect.py --replay
python3 -B bsd-reflect/check_reflect.py --inventory
python3 -B bsd-reflect/test_reflect.py
~~~

All 30 new modules built independently. Lean reported no axioms for 46 theorems and 15 definitions. The [fresh replay](../verification/bsd-reflect/replay.txt#L2896) compiled 636 modules, checked all three binder domains against the locked input and rejected a corrupted proof of [br_return](BRReturn.lean#L73). The general proof used 4,904 declarations including 3,958 theorems without Lean natural numbers or the field model. With the [closed instance](BRModel.lean) the empty kernel replay covered 8,156 declarations and 6,399 theorem statements. The [inventory](../verification/bsd-reflect/summary.json) records 82 inherited host declarations and 14 project primitives. Eliminating those dependencies remains open.

The guard discarded and successfully retried BRGenerate and BRModel during the separate build. During the fresh replay it retried HRLink twice, then BFTwelve, BHCBase, BHDescent, BXAdvance and BRScale once each.

The inventory comparison and all [15 tests](test_reflect.py) passed. Ten use exact fractions. Five check the saved proof, including rejection of an extra premise, altered inherited statements, missing parts of the conclusions and dependence of the readings on the answers they are meant to recover. All 358 earlier tests passed, including the datum lock and thermodynamics checks.
