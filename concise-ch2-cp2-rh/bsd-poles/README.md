# How the first independent choice selects powers of two

The [general internal BSD equality](../bsd-general/BUClaim.lean) remains open. The result here concerns the actual independence test, including an unconditional first step on the cubic the datum selects. The same calculation chooses a growing prime exponent at which the original growth test can be read.

Use ordinary coordinates to describe the relations. Take

$$
y^2=x^3+Ax+B,\qquad D=4A^3+27B^2,\qquad h=6D^2\ne0
$$

with signed integral $A,B$. Call an abscissa a **pole at two** if its reduced denominator is even. The [first choice theorem](BPoFirst.lean) is

$$
\begin{aligned}
\text{BUIndependent}(1)
&\iff \text{there is a rational point with a pole at two}\\
&\iff \text{there are }2h+1\text{ distinct rational abscissas}.
\end{aligned}
$$

The number is a sufficient list size. There is no height cutoff on a search for those abscissas. The [proof](BPoExtract.lean) takes any such list and returns a pole on the list or on a single chord through two of its members.

For the [prime cube](BPoEight.lean) the norm of the recovered prime is two. Cubing gives eight. Contact with $y^2=x^3+8$ at $(1,3)$ satisfies $4(z+2)=1$, so $z=-7/4$. This position is free over the empty family. Thus the original [independence predicate](../bsd-general/BUChain.lean) holds at depth one, at every recovered turn. This proves a lower bound of one in Lean. Exact rank one and the first fading estimate are separate assertions.

## Why an even denominator forces freedom

The [definitions](BPoBase.lean) use the signed rows and multiplication already present. A fraction is clear at two if an odd whole multiplier clears it to a whole row. For any even whole $k$, keep a live $x$ if **some** whole multiplier clears $kx$ to an odd row. Write $P_k$ for that family. In particular $P_2$ is the set of poles at two. [Descent on the clearing count](BPoParity.lean) removes common factors of two. If the test for $kx$ fails, $kx$ has an even numerator and an odd denominator. [Addition, subtraction, multiplication and the square test](BPoClear.lean) are proved on these same rows.

### Closure is a calculation on one line

Let $x,y,z$ here be the three abscissas, with line of slope $m$ and intercept $b$. For $x=z$ the conclusion already holds. Otherwise the [three symmetric readings](BPoVieta.lean) give

$$
m^2=x+y+z,\qquad xy+(x+y)z+2mb=A,\qquad b^2=xyz+B.
$$

For $x,y\in P_k$ the reciprocals of $kx,ky$ are clear at two. Put $p=1/(k^2xy)$, $d=kp$, $R=kd$ and $a=d(x+y)$. [All four are clear](BPoWeights.lean), and $R$ is even after odd clearing. If $z$ fails, then

$$
d m^2=a+p(kz),\qquad (kR)b^2=kz+(kR)B
$$

are both clear. [Their product](BPoCross.lean) is $(Rmb)^2$, so $Rmb$ is clear. The middle reading gives $1+a(kz)+2Rmb=RA$, impossible modulo two. This proves [line closure](BPoLine.lean), including the repeated inputs allowed by the original rule.

### Tangency supplies the strict failure of recovery

For any member write $x=a/b$ with $a$ odd and $b$ even. The [cleared cubic](BPoTangentScale.lean) gives
$H=b^3y^2=a^3+Ab^2a+Bb^3$ odd, so $y\ne0$. The [tangent calculation](BPoTangent.lean) returns $z$ satisfying

$$
(4bH)z=(3a^2+Ab^2)^2-8aH.
$$

The right side is odd. Thus $z\in P_{2b}$ and $x\notin P_{2b}$. The closed family $P_{2b}$ witnesses that $z$ cannot recover $x$ over the empty family. The same reasoning works at **every** new position in the span, since that span stays in $P_k$. This is precisely [BUFree](BPoFree.lean).

### The converse uses both secants

If the list has no pole, [choose a common odd clearing](BPoChoose.lean) for its abscissas. Put $r=2h$. Assign each cleared abscissa the complement of its residue in $1,\ldots,r$. [Removing labels from the original count scan](BPoCrowdScan.lean) gives a pair $x,u$ with difference a multiple of $r$ after odd clearing.

Use both lines through $(x,\pm y)$ and $(u,v)$. If neither returns a pole, both slopes are clear by the sum of abscissas and the square test. Then $v-y$ and $v+y$ are multiples of $r$ after odd clearing. Their difference gives $2y$. The first slope times $v+y$ gives $x^2+xu+u^2+A$, differing from $3x^2+A$ by $(u-x)(2x+u)$. Thus the [two readings](BPoPairTest.lean) force

$$2y\equiv0,\qquad 3x^2+A\equiv0\pmod r$$

after odd clearing. Substituting in the cubic gives $2(B-2x^3)\equiv0$. Squaring by a difference of squares gives $2B^2\equiv8x^6$. Cubing the second reading gives $A^3\equiv-27x^6$. Hence $2D\equiv0$, so [the mask itself](BPoMask.lean) is a multiple of $2h$ after odd clearing. Cancelling $h$ would clear $1/2$ with an odd multiplier, a contradiction. Conversely a first choice supplies lists of any size by [the existing strict drops](../bsd-growth/BKMarks.lean).

## What changes at greater depth

Let $C$ be the preceding closed family and $x$ free over $C$. The strict drops within $C[x]$ give [arbitrarily long lists](BPoOrder.lean) outside $C$ such that two different members cannot both recover one another over $C$. A chord returning to $C$ would do exactly that. So the [pole extracted above](BPoSpan.lean) remains outside $C$, belongs to $C[x]$ and is itself free over $C$.

[At each possible last step](BPoRelative.lean) the generator and all witnesses of failed recovery can therefore be required to be poles. The earlier chain is kept as given. The new span may be smaller. This does not show that the chosen generators at all earlier steps can simultaneously be replaced, or that every pole outside $C$ is free over $C$.

## Which powers can the lattice see?

The converse is a check on the proposed identification. [BPoRatio](BPoRatio.lean) compares $x$ to a position $z$ in its span. It requires

$$
bx=a,\qquad uz=v,\qquad u=bdc
$$

with $a,v,c$ odd and $b$ even. The [exact characterization](BPoExact.lean) for any pole $x$ and positive count $d$ is

$$
\mathrm{BPoRatio}(x,d)\quad\Longleftrightarrow\quad d=4^k h'\ \text{for some count }k\text{ and odd count }h'.
$$

To see necessity, write $y,w$ for the ordinates at $x,z$. The cleared cubics give odd $H=b^3y^2$ and $J=u^3w^2$. Each [denominator times its odd reading](BPoDenominator.lean) is a rational square, since $bH=(b^2y)^2$ and $uJ=(u^2w)^2$. Multiplying and dividing out $b^2$ gives

$$
d(cHJ)=(byu^2w)^2.
$$

Remove all factors of two from $d$ using the [existing prime block](../bsd-product/BXBlock.lean). If the power removed were twice a power of four, cancelling the square would leave twice an odd whole row equal to a rational square. [Clearing that square root](BPoOddSquare.lean) with at least one side odd contradicts parity. For sufficiency, repeat the tangent and absorb any extra odd factor into the final clearing and numerator.

In particular, **the powers of two obtained from any pole are exactly $1,4,16,\ldots$**. The same set occurs whatever the earlier choices were. This rules out recovering the number of independent choices by counting the available scales at two. The coefficients on those scales and the incidences between different spans are separate information.

## Reading the same totals on moving slices

Take any pole $x$. Write $G$ for the row after $i>0$ divisor scans of the original coefficient $F$. Let $M_X(m)=\sum_{j\le m}(m+1-j)X(j)$. The [denominator ratio](BPoRatio.lean) compares $x$ with another abscissa in its own span. Keep powers of two $d$ which occur as the ratio of the largest powers of two dividing their reduced denominators. The odd factors in the tangent identity above show that **every $4^k$ occurs**, by repeated contact.

Choose such a $d$, keep only indices $d$ times an odd number, and write $X_d$ for that slice of $G$. The [exact comparison](BPoWindow.lean) is

$$
\frac{M_{X_d}(d(m+1)-1)}{dG(d)}=M_{X_1}(m).
$$

The mask omits two. At the first pass $G(d)=1$ and at every positive pass [the factor is positive](BPoPositive.lean). At depth zero the factor vanishes for $d>1$. Lean multiplies through the displayed quotient. [Removing multiples of two](BPoRough.lean) is the same for every mask $2d$ used here.

[The moving test](BPoMoving.lean) is equivalent to the original $\mathrm{BOFades}(F,i)$. For every fixed magnification $l>0$ and band $c$, eventually

$$
l\,|M_{X_d}(d(m+1)-1)|\le dG(d)m^2
\quad\text{whenever}\quad d\mid m,\qquad d^2\le m\le c d^2
$$

for all the observed powers $d$. One cutoff covers all $d$ in this test. Both implications use the [existing sampling result](../bsd-center/BCnSample.lean) on the fixed odd slice with base four. The forward implication excludes powers of two with odd exponent. The reverse constructs every power of four within the chosen span. The normalized identity is what permits the slice to vary with the endpoint.

A single free choice already supplies these scales at every positive depth. This explains why counting scales cannot count independent directions. The bound still has to be derived from the existence of the required chain, and the converse has to produce a chain from the bound. The initial estimate at depth zero in [bu_step](../bsd-general/BUClaim.lean) is also open.

## How large are the contributions before cancellation?

A [separate mathematical argument](MASS.md) uses the existing prime and prime-square readings at every depth. At arbitrarily large endpoints $N=2d^2$, $d=4^j$, the double total of the absolute values is at least a fixed positive multiple of $N^2$. If $G(t)<0$, the positive and negative contributions separately reach that size at the same arbitrarily large endpoints $N=2td^2$. This is a calculation in ordinary coordinates awaiting Lean formalization. It leaves the size of their difference open.

## Finite checks

[Exact arithmetic](readings.py) checks 548 secants on six cubics, including 12 with both inputs poles, five collisions at the mask scale, eleven strict tangent steps and six vertical cases. On $y^2=x^3-x+1$, take $(1,1)$ and $(5,11)$. The odd clearing $1587$ makes the gap a multiple of $6348$. The two signs give $1/4$ and $3$. An even clearing would give a false collision on $y^2=x^3-x$ at $-1,1$.

The ratio test uses seven starting poles and 119 comparisons, including secants outside the repeated tangent sequence. The test checks all 1,799 choices of starting pole and positive $d\le257$. It finds 1,204 returns, exactly those with an even exponent at two. The weaker test of an odd numerator alone would also accept individual comparisons where an even denominator remains. Requiring the multiplier $c$ to be odd eliminates these extra comparisons.

The moving calculation checks 192 positive-depth windows on two curves, with ratios $1,4,16$. On $y^2=x^3+8$ at depth one, $d=16$ and $m=256$ give $N=4111$. The selected total $50016$ divided by $16$ returns $3126$. These finite checks give no eventual estimate.

## Verification

Run from the parent directory.

~~~sh
python3 -B bsd-poles/check_poles.py --build
python3 -B bsd-poles/check_poles.py --replay
python3 -B bsd-poles/check_poles.py --inventory
python3 -B bsd-poles/test_poles.py -v
python3 -B bsd-poles/test_mass.py -v
~~~

The [entry point](BPoReturn.lean#L75) uses the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). Its [conclusion](BPoReturn.lean) retains the earlier results and each hypothesis about the coefficients, mask and depth. [The model](BPoModel.lean) uses the concrete tower only after the general proof. [The checker](check_poles.py) pins the predecessor, checks the binder domains during replay and tracks which observables each proof uses.

The [fresh replay](../verification/bsd-poles/replay.txt#L4669) rebuilt 1,114 modules, including the 38 here. The single-process guard discarded two object writes and repeated both builds. Each of the 80 new theorems and 13 definitions reported no axioms. The kernel checked the three input domains against the locked theorem and rejected a corrupted proof of `bpo_return`. The direction, view and polar selection files matched `4fe8bb34e` byte for byte.

The [inventory](../verification/bsd-poles/summary.json) records 6,204 declarations and 4,960 theorems in the general proof without Lean natural numbers or the field model. Including the closed instance, the empty kernel checked 9,456 declarations and 7,401 theorem statements. The only direct import outside the new package is [BCnReturn](../bsd-center/BCnReturn.lean). The inherited foundation includes 82 host declarations, 14 project primitives and 13 generated recursors. Lean supplies types, propositions, binding, predicate quantification, reduction and kernel checking. Elimination of these dependencies remains open.

All 577 inherited regression tests passed. The [nine package tests](test_poles.py) passed, including three finite calculations and six checks on the saved proof evidence. They verify the ledger and reject an extra premise, dependencies between measurements, missing conclusions, deleted proof steps and a changed predecessor. Both [sign tests](test_mass.py) passed. They check the two contributions separately on a moving slice and the finite inequalities on 30 curve and depth combinations. The seven datum lock tests passed.
