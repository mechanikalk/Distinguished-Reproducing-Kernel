# Intersections of directions and the signed totals

The [general internal BSD equality](../bsd-general/BUClaim.lean) remains open. Two different counts appear in the data. At a fixed denominator threshold, the line rule gives **at most one new class**. In a signed total, a fresh prime can occur in **each of the divisor passes**. The [comparison](BInComparison.lean) uses the same curve, primes and coefficient row for both calculations.

## One denominator layer

Use ordinary coordinates to explain the existing [pole test](../bsd-poles/BPoBase.lean). For even $k$, let $P_k$ contain the rational abscissas $x$ for which a whole multiplier clears $kx$ to an odd integer. For $k=2^d$ with $d>0$, membership says that the reduced denominator of $x$ is divisible by $2^d$. Each $P_k$ is [closed under the line rule](../bsd-poles/BPoFree.lean). Write $C[x]$ for the positions recovered from a closed family $C$ and $x$.

Take $x,y\in P_k$ with different abscissas. Either choice of signs gives a third abscissa $z$. The [secant rule](BInCross.lean) is

$$
z\in P_{2k}\quad\Longleftrightarrow\quad
(x\in P_{2k}\ \longleftrightarrow\ y\in P_{2k}).
$$

If only one input is deeper, a deeper output would put the other input there by the same line. If both inputs are deeper, closure suffices. The new case has both inputs outside $P_{2k}$. Then $kx$ and $ky$ are odd after odd clearing. Suppose $z$ also stays outside. Put $R=1/(xy)$ and $D=R/k$. The [parity calculation](BInLayerSum.lean) gives

$$
D(x+y)=\frac{kx+ky}{(kx)(ky)}
$$

even after odd clearing. The [line calculation](BInLayerLine.lean) multiplies $xy+(x+y)z+2mb=A$ by $R$, where $m$ and $b$ are the slope and intercept. The result is

$$
1 + D(x+y)(kz) + 2Rmb = RA .
$$

Here $kz$ clears at an odd multiplier. The [square calculation](../bsd-poles/BPoCross.lean) gives the same for $Rmb$, and $R$ is even. This leaves one odd unit. Reversing the first two inputs covers the case $x=z$.

Consequently $P_{2k}[x]=P_k$ for every $x\in P_k\setminus P_{2k}$. If $y$ is another such position, the third position is deeper and recovers either input from the other. [No member of $P_k$ is free over $P_{2k}$](BInLayer.lean). This observation concerns the *entire* deeper family. The earlier family in an independent chain need not contain it.

## A common threshold for all directions

Fix any closed $C$ and any $x$ free over $C$. For **every** $i\ge0$ there is a position $z$ in $P_{2^{i+1}}\cap(C[x]\setminus C)$ free over the same $C$. The [induction](BInReach.lean) starts with [pole extraction](../bsd-poles/BPoSpan.lean). Suppose we have reached $P_k$ at $u$. Take a strict drop to $y$ which cannot recover $u$ over $C$. Apply the same result inside $C[y]$ to obtain a second member $v$ of $P_k$. If neither member is deeper, the chord gives a member of $P_{2k}$. It cannot lie in $C$, since that would let $v$, and hence $y$, recover $u$.

Choose the threshold before following an independent chain of length $s$. [At each step](BInPoles.lean) choose one such pole over the actual predecessor $C$. Let its signed point be $P$. Keep the old corners, add $P$, and intersect the lines from $-P$ through the old corners with the cubic again. Each new corner recovers the pole over $C$ and lies in its span over $C$. [Every new corner is free over $C$](BInPolesStep.lean). The next step retains the full original enlargement. No equality between the original span and the selected pole's span is assumed.

The result has $s$ distinct marked abscissas and $t-1$ signed affine corners for $t=2^s$. All corners reach the chosen threshold. Including the empty choice gives $t$ vertices. Outside a finite exceptional set of primes the signed pairs occupy distinct cells. Writing $c_p$ for the remaining affine count, the projective count and the signed prime label satisfy

$$
N_p=c_p+t,\qquad a_p+N_p=p+1.
$$

In each corner's own span the [denominator ratio](../bsd-poles/BPoRatio.lean) $t^2=4^s$ occurs.

### A check using only one enlargement

Fix one pole $x$ at the chosen threshold free over $C$. Take a strict drop from $x$, and reach the threshold again inside the smaller span. Repeating gives nested spans. Working from the innermost span out, each next mark lies outside the preceding span. [The same line construction](BInNested.lean) now gives cubes of **any finite dimension** inside $C[x]$. Every corner is free over the original $C$. The [control](BInControl.lean) and [independent construction](BInJoint.lean) both give the very same comparison of counts, ratios and signed totals. Only the latter starts with a chain testing freedom over each enlarged family.

On the [selected cubic](BInSeed.lean), contact at $(1,3)$ gives $x=-7/4$ on $y^2=x^3+8$. This one position supplies the control at every dimension. The argument gives no upper bound on the rank of this curve.

## What the totals count

Let $F$ be the original signed coefficient row, or any one of its ordinary divisor layers. Use $D$ now for the divisor sum. The [proper divisor scan](BInPass.lean) $T$ stops just before the current entry. Write

$$
G_i=T^i F,\qquad
M_G(N)=\sum_{m=1}^N (N+1-m)G(m).
$$

Restoring the last entry gives $G+TG=DG$. [Iterating](BInStack.lean) shows that $M_{G_i}$ is the $i$th forward difference in the ordinary divisor depth. At any order $s$, [both the row and the double total](BInThreshold.lean) vanish before $2^s$ and equal one there. Indeed, every proper divisor of a positive count less than $2r$ is less than $r$. At $2r$ the old first term at $r$ is counted once.

Take $s=i+1$, $U=TG_i$, $H=DG_i$, and $a=F(p)$. For $p\nmid m$ the [prime identity](BInEdge.lean) is

$$
U(pm)=aU(m)+sH(m).
$$

The [proper divisors of $pm$](BInSplit.lean) consist of all divisors of $m$ and $p$ times the proper divisors of $m$. The first part contributes one new copy. The second carries the previous copies because [the two scans commute](BInCommute.lean). The formula includes omitted primes and allows negative readings.

Keep only indices prime to $p$ in $U,H$ and take their double totals at $m$, giving $X,Y$. Keep indices divisible by $p$ exactly once in $U$, and take the double total $Z$ at $N=p(m+1)-1$. [Both summations](BInFace.lean) preserve the relation with one scale factor,

$$
Z=p(aX+sY).
$$

For $p\ne2$ at $m=2^{s-1}$ the three readings are $0,1,ps$. Hence [the multiplier $s$ is unique](BInRead.lean), whatever label is proposed at $p$. At the [next threshold](BInGrid.lean) $m=2^s$, $X=1$. With $s$ fixed, the second reading uniquely recovers $a=Z/p-sY$. On the original row this is precisely the signed label from the projective count at each prime outside the exceptional set.

### Intersections of prime factors

For a prime $p$, order $i$ at $p^i$ gives one, and all higher orders give zero. Suppose order $i$ gives $v$ at $m$ with all higher orders zero there. For any fresh prime $p\nmid m$, [the next order at $pm$](BInInsert.lean) gives $(i+1)v$ with every higher order again zero. The part multiplied by $a$ has disappeared. This rule can be repeated. For example, at order four the weights at $2^4$, $2^2\cdot3\cdot5$ and $2\cdot3\cdot5\cdot7$ are respectively $1,12,24$.

These weights are observable on the full signed totals. For $m>1$ the [three consecutive endpoints](BInJump.lean) give

$$
M_{G_i}(m)-2M_{G_i}(m-1)+M_{G_i}(m-2)=G_i(m).
$$

The [order two comparison](BInLaw.lean) also reads the difference directly on three ordinary divisor layers. It gives one on a prime square and two on a product of distinct primes.

## What is still open

[The growth comparison](BInFade.lean) uses the original tests. If the tests at **all** depths less than $s$ hold, then

$$
M_{T^sF}(N)=o(N^2) \quad\Longleftrightarrow\quad \mathrm{BOFades}(F,s).
$$

For the original $F$, [BUBSD](../bsd-general/BUClaim.lean) asks for the equivalence of the right side with existence of an independent chain of length $s$. The initial estimate at depth zero is still open. The local multiplicity is fixed by the number of scans even at depths where no chain has been supplied. The open step concerns cancellation over all indices as the endpoint grows, in both directions of the rank comparison. The finite exceptional set for a cube may grow when the cube or the denominator threshold changes.

A counterexample would require a realization of the datum and a nonsingular equation at some fixed depth. It would have to exhibit either an independent chain with a fixed positive proportion of the square scale reached in magnitude arbitrarily late, or a fading total together with a proof excluding every chain of that length. The nested construction shows how the same comparisons arise without testing freedom over the successive spans. It supplies neither of those counterexamples.

## Exact finite checks

[The secant tests](test_layers.py) cover 4,718 signed secants. The 370 cases of equal positive denominator exponent $d$ give a stronger pattern in these samples. One sign gives exponent $d+2$, the other at least $d+4$. The Lean claim concerns passage to the next threshold. At exponent zero, $(-2,0)$ and $(1,3)$ on the selected cubic give $(2,4)$, so strict increase would fail there.

[Four successive positions](corners.py) from $-7/4$ have denominator powers $4,16,64,256$. The reverse order gives 15 signed corners on 13 abscissas. At $p=61$ they occupy 15 cells on nine reduced abscissas, with $c_p=60$, $N_p=76$ and $a_p=-14$. The four passes give $X=0,Y=1,Z=244$ at $m=8,N=548$. At $m=16,N=1036$ the readings are $1,28,5978$, recovering $5978/61-4\cdot28=-14$. At 41 the corners occupy only 13 cells, and at 13 one denominator fails.

[The signed tests](test_readings.py) compare ordinary divisor sums and proper scans separately through index 1,000 on four curves, three starting depths and six difference orders. They include omitted primes and two controls on the endpoint and the exponent. For $p=7$, $s=1$, $m=2$ on the selected cubic, stopping at $14$ gives $+5$ while the required endpoint $20$ gives $-7$.

## Verification

Run from the parent directory.

~~~sh
python3 -B bsd-intersections/check_intersections.py --build
python3 -B bsd-intersections/check_intersections.py --replay
python3 -B bsd-intersections/check_intersections.py --inventory
python3 -B bsd-intersections/test_intersections.py -v
python3 -B bsd-intersections/test_layers.py -v
python3 -B bsd-intersections/test_readings.py -v
~~~

The [entry theorem](BInReturn.lean) takes the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). The only direct import outside the package is [BPoReturn](../bsd-poles/BPoReturn.lean). The [closed instance](BInModel.lean) takes the concrete tower from `polar_closed`, recovers the same input and applies the general theorem. Only this instance uses the field model. The [checker](check_intersections.py) pins the supplier, checks the input domains during replay, and separates the proofs of the chord and divisor identities. The common comparison retains the earlier conditional consequences of fading in [BCuOutput](../bsd-cube/BCuOutput.lean). Its proof has no dependency on the freedom test or either history of choices.

The [fresh replay](../verification/bsd-intersections/replay.txt#L4827) compiled 1,154 source modules including the 40 in this package. The shared guard discarded six object writes and repeated those builds. All 74 new theorems and 22 definitions reported no axioms. The kernel checked all three binder domains against the locked theorem and rejected a corrupted proof of `bin_return`. The direction, view and selection files match `4fe8bb34e` byte for byte.

The [inventory](../verification/bsd-intersections/summary.json) counts 6,298 declarations and 5,032 theorems in the general result without Lean natural numbers or the field model. With the closed instance the empty kernel replayed 9,550 declarations including 7,473 theorems. The general proof retains 82 host declarations, 14 project primitives and 13 generated recursors. Lean still supplies types, propositions, binding, predicate quantification, reduction and kernel checking. Elimination of these dependencies remains open.

All 588 inherited tests passed, including the seven lock tests and the thermodynamics example's 134 tests. All 15 tests here passed. The [six evidence checks](test_intersections.py) verify the saved inventory and reject an extra premise, dependencies between measurements, missing conclusions, deleted proof steps and a changed supplier. The other nine cover signed secants, corners, weights and totals. The finite checks serve as controls and supply no premise to Lean.
