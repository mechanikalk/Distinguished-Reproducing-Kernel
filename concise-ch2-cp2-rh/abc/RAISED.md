# Sums of two odd powers

Fix one odd degree $d=2i+1$. Consider only coprime positive sums whose two summands are $d$-th powers. [The uniform estimate on this family](AbcRaisedDescent.lean#L27) is equivalent to ordinary abc for all positive indices. A coefficient valid for the family at $j=(k+1)d-1$ works unchanged for every sum at $k$. **Constructing such a coefficient remains open.**

For example, a common coefficient at index $5$ for pairs of cubes would work at index $1$ for arbitrary pairs. To recover all indices using cubes one needs bounds at $5,8,11,\ldots$. The choice of degree can be made once for the whole argument.

[Counting prime occurrences in the quotient](ODD-LIFT.md) gives a uniform coefficient through index $d-1$ when the excess at new primes is at most a fixed multiple of the original radical. This leaves the required indices $(k+1)d-1$ open.

## Why compare powers?

A prime image containing a positive count also contains each positive power of that count. Conversely, a prime image containing a power must contain the base. This lets us keep the two input prime sets fixed while changing the output of addition. Which change of the output radical does this permit?

Repeating multiplication the same number of times on the two inputs is an exploratory choice. There is no preferred degree in the datum. Odd indices have a particular advantage. The image of multiplication by the original sum contains the new sum. For $c=a+b$ and $Z_j=a^j+b^j$, distributivity gives

$$Z_{j+2}+abZ_j=cZ_{j+1}.$$

Starting at $Z_1=c$, [removing a known multiple of $c$](AbcOddPowerDivides.lean#L19) proves membership at every odd index, including when a summand vanishes. The comparison of radicals below is for positive coprime inputs. All powers, sums, prime images, order comparisons and factorizations are operations on the recovered rows.

## Two readings of one quotient

Put $x=a^d$, $y=b^d$, $C=x+y$ and $C=cq$. Let $r=\operatorname{rad}(abc)$ and $s=\operatorname{rad}(xyC)$. A common prime of $x,y$ would divide both $a,b$, so the powered pair is coprime. [Every prime of the new product](AbcRaisedSupport.lean#L19) divides the old product or $q$. This yields $s\mid rq$. Each original term divides its new value, so $r\mid s$. [Cancelling the positive $r$](AbcRaisedExact.lean#L19) gives

$$s=ru,\qquad q=ug,\qquad sg=rq.$$

Here $u$ accounts for the new primes. Can we identify $g$ without starting from these divisibilities? Read the two repeated parts $A=c/\operatorname{rad}(c)$ and $B=C/\operatorname{rad}(C)$ separately. For $T=\operatorname{rad}(a)\operatorname{rad}(b)$ the two coprime factorizations give $rA=Tc$ and $sB=TC$. It follows that $sB=rAq=sgA$. [Cancellation gives $B=Ag$](AbcRaisedRepeat.lean#L19). This includes primes already in $c$ whose multiplicities grow.

Two examples in ordinary notation illustrate why both readings matter. They supply no premises to the proof.

| $a+b=c$ | $a^3+b^3=C$ | $q$ | $r$ | $s$ | $u$ | $g$ | $A$ | $B$ |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $1+2=3$ | $1+8=9$ | 3 | 6 | 6 | 1 | 3 | 1 | 3 |
| $1+3=4$ | $1+27=28$ | 7 | 6 | 42 | 7 | 1 | 2 | 2 |

[Existence](AbcRaisedData.lean#L31) supplies the powers, sum, product, radical, both repeated parts, the quotient and its two factors together. [Every reading agrees up to rows](AbcRaisedData.lean#L55) for fixed inputs and degree. The unit degree is included. The existing $1+1$ point supplies an input at every degree.

## Descent of the coefficient

Set $t=2i$, $j=kd+t$ and $L=j+1=(k+1)d$. [The height comparison](AbcRaisedHeight.lean#L17) sums $a\le a^d\le ac^t$ and $b\le b^d\le bc^t$ and cancels $c$. Thus $c\le C\le c^d$ and $q\le c^t$.

Suppose a reading fails with positive coefficient $H$, so $Hr^{k+1}<c^k$. [Raising the strict inequality](AbcRaisedCompare.lean#L21) gives

$$H^d(sg)^L=(Hr^{k+1})^d q^L < c^{kd}q^L
\le c^{kd+t}q^j=C^j.$$

The [last inequality](AbcRaisedBudget.lean#L17) spends just one factor $q\le c^t$. [The comparison](AbcRaisedTransfer.lean#L21) holds for every coefficient at most $H^d$ and every radical input at most $sg$. In particular, $H\le H^d$ and $s\le sg$. A bound on the powered family at $j$ therefore rules out the original failure at $k$ with the same coefficient. The common index is [constructed before the pair](AbcRaisedDescent.lean#L18). In the other direction any bound for all sums restricts to powered sums at the original index.

## What counting proves

The [family predicate](AbcRaisedPair.lean#L18) tests only the two powers. [Count all its positive coprime sums through height $Y$](AbcRaisedSparse.lean#L21), with the order of the summands retained. For each fixed count $L$ and every sufficiently large $Y$, the result gives a bound $W$ with

$$L W^i<Y.$$

The [counting convention](AbcCensus.lean#L22) bounds the length of each listing without repetitions up to row agreement. The proof selects a base $B_0$ with $Y\le B_0^d$ and $L B_0^{2i}<Y$. Each summand is strictly below the sum, hence both bases are below $B_0$. The code $B_0 a+b$ fits below $W=B_0^2$ and recovers both bases by division. A comparison of powers gives $W^i=B_0^{2i}$. No abc test or multiplicity cutoff enters this count.

## The remaining estimate at one output

For positive $k$ put $\ell=k+1$. At each exact repeated part $z=C/\operatorname{rad}(C)$, [keep only](AbcRaisedRoot.lean#L17) powered pairs and positive labels $h$ satisfying

$$h^\ell\le z,\qquad (hs)^\ell<C^k.$$

[The target](AbcRaisedRoot.lean#L21) asks for a bound $W$ on these labelled entries with $(W+1)^\ell\le z$ for every sufficiently large $z$, separately at each positive index. [This too is equivalent to abc](AbcRaisedDescent.lean#L51). The forward direction restricts the [full count](AbcOutputRoot.lean#L47). For the reverse direction a single powered exception at index $j$ supplies, at $2j+1$, every label through $W+1$ whenever $(W+1)^{2j+2}\le z$. [Those distinct entries](AbcRaisedRoot.lean#L39) contradict the proposed bound. Thus the repeated part is bounded. The existing height comparison bounds the powered sum, and $c\le C$ bounds the original one.

The unconditional count through $Y$ omits labels. It cannot exclude a single pair with a long run of labels. Also, increasing $d$ improves the exponent in that count while raising the required comparison index $j$. [Earlier estimates at exact $z$](SLICES.md) allow a larger right side or restrict the labels or multiplicities. A proof of the displayed counting target at one fixed odd degree for all positive indices would finish the argument. No such proof is supplied here.

[AbcRaisedLaws](AbcRaisedLaws.lean#L20) packages the constructions and comparisons. [abc_return](AbcReturn.lean#L33) derives the result from the locked selection before recording it. [abc_model](AbcModel.lean#L18) supplies the closed instance. The [verification notes](README.md#verification) cover both and explain the remaining foundation dependencies.
