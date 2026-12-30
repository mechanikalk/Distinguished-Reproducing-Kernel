# Does the same reference give the curve's local counts?

For $Y^2=X^3+8$ the answer is **exactly at two**. At every other prime, three familiar affine points already rule it out. The internal rank and order comparison survives. The attempt to carry its single reference unchanged into the Euler factors fails.

[The public theorem](BQReturn.lean) starts at the three original binders of [polar_select](../polarization/RHPolarSelection.lean). It supplies the curve, its two generating points, the prime of norm two, and an actual order. It proves the comparison for every order at this prime. All counts, signs and shifts below use the same unit. Equality of values means agreement of rows.

## The direct identification

Take $W=(-2,0)$ and $G=(2,4)$. [The earlier generation theorem](../bsd-height/BHReturn.lean) gets all rational points from $W,G$ and shows that the points generated from $G$ alone form an infinite family. The [exchange test](BQExchange.lean) asks whether each point in this family has a partner outside it on a line through $W$ with equal changes of shifted area per unit of distance from $W$. The two shifts may be different. Both must be live.

The three tests agree at **every** candidate reference $z$ on the recovered axis.

1. The two rational families pass the exchange test.
2. The first trace vanishes with a live first change in $z$.
3. The area at shift one agrees with the point count of this cubic at two.

The first test already forces the reference at $G$. The [chord calculation](../bsd-match/BMFit.lean) gives $-z/3=(1-z)/4$, hence $z=-3$. Conversely every generated point has a live square distance from $W$. Its partner has complementary distance with product twelve, so both distances cannot be rational squares. This proves the exchange on the full family. The [signed Gram test](../bsd-depth/BDLaw.lean) on the same graph reads rank one at the exhibited split.

[The four cells at two](BQTwo.lean) give a separate measurement. Exactly $(0,0)$ and $(1,1)$ answer. With infinity included the count is three. The area at shift one is $-z$. Thus the third test singles out the same reference. This area equals three at the trace zero, so the area itself has no zero there.

## Why the agreement stops at two

[Reduce the original chord](BQThree.lean) at an arbitrary other count prime. The points

$$
(1,3),\qquad (2,4),\qquad (2,-4)
$$

remain distinct. The first abscissa separates the first point. Equality of the other two ordinates would make the prime divide eight. [Three distinct hits](BQHits.lean) cannot yield a count of two affine hits. Consequently the [projective count equals three exactly at two](BQSelect.lean). Equivalently, testing the original $z=-3$ in the columns at a prime $p$ gives its point count at shift one if and only if $p=2$. This uses no estimate on Frobenius eigenvalues.

At two both linear terms vanish at $(0,0)$. At three they vanish at $(1,0)$. [The critical point test](BQCritical.lean) excludes every other prime. Away from two and three, $3x^2$ and $2y$ can both vanish only where the cube and the square vanish, forcing the prime to divide eight. The match at two occurs at a singular reduction of this equation. We make no identification of the quadratic there with a bad-prime Euler factor.

## Reading each prime separately

[CountRead](../number-theory/CountDivisorRead.lean) already reads a predicate once at each successive unit step. At step $t$, divide its predecessor by $p$ to obtain $t-1=py+x$. [The grid theorem](BQGrid.lean) proves that positive steps through $p^2$ and pairs below $p$ determine each other up to row agreement. [The hit test](BQCell.lean) compares the two remainders of $x^3+8$ and $y^2$. [Existence and uniqueness](BQRead.lean) use the earlier counting rule, with no trace in the definition. Write $A_p$ for the affine hits. The convention $N_p=A_p+1$ includes the one point at infinity. In usual projective coordinates, putting $Z=0$ in $Y^2Z=X^3+8Z^3$ leaves only $[0:1:0]$. This interpretation of the extra unit is external.

Take one existing [column step](../hp-coefficient/HVSequence.lean) with $p$ as the multiplier. Its columns in ordinary coordinates are $(p+z,z)$ and $(1,1)$. [The diagonal and area](BQColumn.lean) obey

$$
T=1+p+z,\qquad F(d)+dT=p+d^2.
$$

[The comparison](BQMatch.lean) is exact at any trial displacement. The condition $A_p+T=p$ is equivalent to $F(1)=N_p$. The former uses just the signed difference of the side length and the affine hits. The latter uses the area. [The resulting displacement](BQArea.lean) is uniquely $z=-N_p$. Every value of $d$ is allowed. A trace zero means $N_p=p+1$, whereas $F(1)$ is always live. [The full prime statement](BQPrime.lean) uses one step for every rational prime. When $p$ occurs as a Gaussian prime norm, every realized order at that prime has the same measurements. No such norm representation is assumed for the other primes.

This proves what the comparison selects. Imposing agreement with the local count is the comparison being tested. No premise identifies the RH parameter with the analytic variable of an L-function.

## Repeating the second column

The column $(1,1)$ is already present after one update. Using the same displacement again sends $(u,h)$ to $(pu+h+zu,h+zu)$. [The existing continuant](../RHContinuant.lean) then gives the first coordinates
$$
a_0=1,\qquad a_1=T,\qquad a_{k+2}+p a_k=T a_{k+1}.
$$
In particular the next term is $T^2-p$. These are the coefficients of the reciprocal of $1-TX+pX^2$ in ordinary power series notation. The trace of a matrix power would start at two and would give $T^2-2p$ instead. This distinction matters for identifying the coefficients in the analytic sum.

[One ordinate](BQRoots.lean) is possible at the abscissa $-2$ because the original factorization has $x+2$ as a factor. Any two distinct ordinates at the same abscissa must sum to $p$. [Partition the count](BQPack.lean) by abscissa. Each [part](BQFibre.lean) contributes at most two hits, and the distinguished part at most one. The [lower and upper bounds](BQBound.lean) are strict, $0<A_p<2p$. The original point $(1,3)$ supplies positivity. Thus $|T|\le p-1$.

[Every length occurs](BQRepeat.lean). [The proof of the power bound](BQPower.lean) keeps two consecutive bounds, $|a_k|\le A$ and $|a_{k+1}|\le B$ with $B=pA$. The next bound is $(p-1)B+pA=pB$. The existing [Box](../RHBounds.lean) expresses signed magnitude by counts and [rpow_at](BQPower.lean) tracks $p^k$. Thus every repetition has $|a_k|\le p^k$. Interpreting the coefficients as those of a local L-factor applies at good primes only.

## Scope of the identification

The [paper](https://zenodo.org/records/20807682) asks for a common arithmetic and analytic rank. For a good prime the [classical affine count convention](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf) gives $a_p=p-A_p=T$. In ordinary notation the substitution $d=p^{1-s}$ gives

$$
\frac{F(d)}p=1-a_p p^{-s}+p^{1-2s}.
$$

Lean proves the polynomial identity before the analytic substitution. The separate argument $d$ moves both diagonal entries. The coefficient one measures change in $z$. Confusing these variables changes which quantity vanishes.

For an independent check, [LMFDB class 576.e](https://www.lmfdb.org/EllipticCurve/Q/576/e/) includes this curve as 576.e4, with rank one and torsion of order two. The [associated L-function](https://www.lmfdb.org/L/EllipticCurve/Q/576/e/) reports analytic rank one. The [short derivative check](ANALYTIC.md) uses the conductor, functional equation sign and two bad factors to verify the order separately. It needs no numerical value of the derivative. Neither database values nor an analytic rank assumption enter the proof.

The local polynomials alone give no argument here that the global L-function has a simple zero at its center. In particular every good local polynomial is live there. The missing implication concerns the order after global assembly and continuation. It also remains to obtain a rank and order identification for general curves.

## Verification

[The checker](check_local.py) pins the [generation ledger](../verification/bsd-height/summary.json) and audits proof dependencies. It checks that the count does not consult the columns, that the column calculation does not consult the point count and that the exchange test does not ask for the trace coefficient. [The closed witness](BQModel.lean) applies the general theorem. [The tests](test_local.py) independently enumerate all primes below 128, compare exact rational shifts and challenge altered proof records.

~~~sh
python3 -B bsd-local/check_local.py --replay
python3 -B bsd-local/check_local.py --inventory
python3 -B bsd-local/test_local.py
~~~

[Fresh replay](../verification/bsd-local/replay.txt#L2606) compiled 552 modules, including the 28 here. All 50 new theorems and 13 definitions reported no axioms. The general proof replayed 4,693 declarations including 3,794 theorems without Lean natural numbers or the field model. The three binder domains matched, and the kernel rejected a corrupted public proof. Including the closed model the [saved inventory](../verification/bsd-local/summary.json) contains 7,945 declarations and 6,235 theorem statements. It retains 82 inherited host declarations and 14 project primitives. Full foundational independence remains open.

The guard discarded attempts after object creation at BQRoots and BQPPartition during the incremental check and at BFShort during the fresh replay. All passed on retry. The saved inventory comparison, 13 new tests and 308 earlier tests passed.
