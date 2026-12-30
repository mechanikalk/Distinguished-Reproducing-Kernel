# Counting sums with the same repeated factors

Fix a positive exponent $k$. Consider ordered coprime positive sums $a+b=c$ with $r=\operatorname{rad}(abc)$ and

$$r^{k+1}<c^k.$$

For each term remove one copy of each of its distinct primes. Write

$$a=Ax,\qquad b=Ry,\qquad c=Ez,$$

where $A,R,E$ are the three radicals. For a prime of multiplicity $m>0$ the corresponding remaining factor has multiplicity $m-1$. The unit has radical and remaining factor both equal to one.

**For each fixed triple $(x,y,z)$ there are at most $k$ such sums, over all heights.** The [public statement](AbcSlopeLaws.lean#L19) also gives [existence and uniqueness of the class](AbcSlopeActual.lean#L51) for every exception, up to row agreement. There is no upper bound on the original multiplicities. The count uses [arbitrary listings without repetitions](AbcCensus.lean#L22). It requires neither chosen representatives of the rows nor an enumeration of all primes.

For example, in ordinary notation $1+8=9$ has $(A,R,E)=(1,2,3)$ and $(x,y,z)=(1,4,3)$. At $k=5$ one has $6^6=46656<59049=9^5$. The bound of five applies to the whole class $(1,4,3)$. This arithmetic example illustrates the statement outside the proof.

## A gap common to two sums

The [earlier gap test](AbcGap.lean#L56) compares two multiples and their translates by the same summand. Use another positive coprime sum $i+j=d$ as the pair of coefficients. The gap between $aj$ and $bi$ is also the gap between $ad$ and $ic$, and between $bd$ and $jc$ in the opposite order.

Suppose $x$ divides both $a,i$, $y$ divides both $b,j$ and $z$ divides both $c,d$. The gap is a multiple of each of $x,y,z$. Coprimality within the first sum [forces their product to divide the gap](AbcSlopeDivisor.lean#L19). If $aj,bi\le xyz$, positivity gives a gap strictly below $xyz$, hence [zero](AbcSlopeCross.lean#L35). Equality $ad=ic$ and coprimality give $c\mid d$ and $d\mid c$. Cancellation [recovers all three rows](AbcSlopeEqual.lean#L17).

## The bound at a fixed exponent

1. Coprimality [gives](AbcSplitRadical.lean#L66) $r=ARE$. Put $T=AR$. From $(TE)^{k+1}<(Ez)^k$ the [power comparison](AbcSlopeLoss.lean#L18) gives $T^{k+1}<z^k$. Thus $z>1$ and $A^{k+1}<z^k$.
2. Use the [leading position](AbcSlopePosition.lean#L18) $g$ of $A^{k+1}$ in base $z$. It satisfies $z^g\le A^{k+1}<z^{g+1}$, so $0\le g<k$. Both the base and the position exist for every exception. The [definition of the class](AbcSlopeKey.lean#L21) uses only the original exception and remaining factors. The position enters later as a way of counting.
3. Take another sum in the same class with $i=Ix$ and $j=Jy$. If its position agrees, $A^{k+1}\le z I^{k+1}$. Apply the other sum's strict comparison to get
   $$(AJ)^{k+1}\le z(IJ)^{k+1}<z^{k+1}.$$
   Thus [the cross product](AbcSlopePowerCross.lean#L18) $AJ$ is at most $z$. The reverse comparison gives $IR\le z$. Multiplying each by $xy$ gives [both inequalities](AbcSlopeExceptions.lean#L36) needed for the common gap to vanish.
4. Every entry of any listing has a position below $k$ and two different entries cannot share one. The [internal comparison of listing lengths](AbcPigeon.lean#L20) gives [the count](AbcSlopeExceptions.lean#L58). The proof works with a relation assigning positions. It uses no choice of a function across the listing.

## Two other readings of the same gap

* For any three specified divisors, restrict the height to $c\le Y$. For every positive $W$ with $Y^2\le Wxyz$, [at most $W$ sums](AbcSlopeList.lean#L40) meet those tests. Divide $Wa$ by $c$ to place each sum at $s<W$ with $sc\le Wa<sc+c$. If two sums share a position then [the inequalities](AbcSlopeNarrow.lean#L33) give $W|ad-ic|<cd\le Y^2$. A positive gap would force $Wxyz\le W|ad-ic|$.
* For the three remaining factors and a count $B>1$, test $Br\le c$ without a height cutoff. The [product identity](AbcSlopeRepeats.lean#L42) $rxyz=abc$ makes this [equivalent](AbcSlopeThreshold.lean#L18) to $Bab\le xyz$. Then $B(a/x)\le z$. If two quotients $a/x,i/x$ have the same leading position in base $B$, the two comparisons $a\le Bi$ and $i\le Ba$ again give $aj,bi\le xyz$. The [bound](AbcSlopeActual.lean#L26) is the leading position of $z$ in base $B$, or $\lfloor\log_B z\rfloor$ in ordinary notation. Lean uses only the recovered counts and division.

The [exception count](AbcSlopeExceptions.lean#L58) reaches 48 declarations in this package, including itself. The [dependency tests](test_abc.py) trace both cross products and the internal comparison of listing lengths. They exclude the conjecture, the exceptional-height bound, the linear cutoff and a multiplicity cap from this derivation. The proof of [coverage and uniqueness](AbcSlopeActual.lean#L51) reaches 16 package declarations and uses no digit expansion.

## What remains open

The chosen comparisons by positions are auxiliary. The sum forces the translation identity, the prime images determine the three remaining factors, and their product divides the common gap. Exact return has not selected a preferred encoding.

The bound $k$ is independent of $(x,y,z)$. A [further count](OUTPUT.md) covers all classes with $z$ below a given ceiling. The total number of occupied classes and their heights remain uncontrolled. Even one exception in each of an unbounded sequence of classes could evade this count. A sufficient next result would bound $z$ alone in every occupied class at each fixed $k$. Indeed $E\le r$ gives $c^{k+1}=(Ez)^{k+1}\le r^{k+1}z^{k+1}<c^k z^{k+1}$ and hence $c<z^{k+1}$. The [height proof](AbcOutputHeight.lean#L20) also gives this comparison for each qualifying positive multiplier. The [height bound](AbcPoint.lean#L86) and ordinary abc remain open.
