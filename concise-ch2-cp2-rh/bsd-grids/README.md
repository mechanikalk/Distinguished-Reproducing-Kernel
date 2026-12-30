# What does one returned grid determine?

**The original [BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** The new [general proof](BGdReturn.lean#L76) starts with the three original conditions of [polar_select](../polarization/RHPolarSelection.lean#L46). [Its conclusion](BGdReturn.lean#L24) separates two issues.

* **Which candidate is being measured?** At every sufficiently late prime, two actual hit cells in different columns identify the short equation within the signed range. A single second difference of the double totals then determines the depth. Every qualifying alternative has the same coefficient predicate, the same attainable spans up to pointwise agreement, the same double totals and the same answers to both tests.
* **What selects that depth?** [bgd_rank](BGdRank.lean#L58) proves that independence at a given depth can be read from one retained grid, the original span rule and three entries of the same double totals. The growth test asks for an eventual bound on those totals. The proof does not establish that the two tests have the same answer.

## One grid, including the positions

Use ordinary coordinates for the recovered rows. Fix integral coefficients $A,B$ and a nonzero mask $h=6(4A^3+27B^2)^2$. Take a prime $p$ missing $h$. The [unique view](../bsd-views/BViRead.lean#L34) with first image $p$ returns $m=p^2$. The [original grid](../bsd-local/BQGrid.lean) scans $t=1+x+py$ for $0\le x,y<p$. A hit reads the selected compact and partner tables through [BBHit](../bsd-block/BBSection.lean#L44). Its test is $x^3+Ax+B=y^2$ modulo $p$.

[bgd_room](BGdRoom.lean#L52) finds two different columns with hits outside a finite set of primes. It uses the previous saving on the **original** coefficient, which leaves at least three affine hits, and a bound of two hits in one column. Neither a rational point nor a successful growth test is required. If $E,J$ also fit the same two cells, subtracting the readings at abscissas $x$ and $a$ gives

$$
(A-E)(x-a)=0\pmod p.
$$

[bgd_pair](BGdPair.lean#L57) cancels the nonzero gap and recovers both coefficients modulo $p$. [bgd_equal](BGdRange.lean) lifts each agreement when both signed representatives have magnitude strictly below $p/2$. Every fixed pair eventually fits that range. [bgd_pins](BGdPins.lean#L35) lets the competing pair vary **after** the prime and two cells are fixed. At one prime there is no unrestricted uniqueness of integral representatives. Adding $p$ to $A$ preserves every cell.

## Three totals fix the depth

For $F=\mathrm{BUCoeff}(A,B,h)$, $G=D^iF$ and $H=\mathrm{BOTotal}(G)$, the unchanged scans give

$$
G(n)=\sum_{d\mid n}(D^{i-1}F)(d)\quad (i>0),\qquad
H(n)=\sum_{a=1}^n(n+1-a)G(a).
$$

[bgd_jump](BGdJump.lean#L27) proves that the three actual readings at $p-2,p-1,p$ give

$$
J_p(H)=H(p)-2H(p-1)+H(p-2)=G(p).
$$

The [prime update](../bsd-order/BOPrime.lean#L55) gives $G(p)=F(p)+i$. If $c$ is the number of affine hits then $F(p)=p-c$ at a retained prime. Thus $i=c+J_p(H)-p$. [bgd_same](BGdSame.lean#L42) proves the full comparison for candidates fitting the same two cells. It transports [each adjoining and its previous span](BGdSpans.lean#L50) and [every exact prime-power product](BGdCoeff.lean#L41). Equality of the two second differences is equivalent to agreement of depths. The theorem preserves the answer to independence across these candidates and separately preserves the answer to growth.

## When does removing cells certify independence?

[BGdCell](BGdCell.lean#L22) tests a rational pair $(x,y)$ at its actual cell. For some positive clearing $d$, the two readings must be counts satisfying

$$
0\le d(x^3+Ax+B)<p,\qquad 0\le d y^2<p.
$$

There is no equality between them in the test. [bgd_point](BGdCell.lean#L43) derives equality. The hit makes the cleared signed gap vanish modulo $p$, and the two ranges make its magnitude strictly less than $p$. Conversely, [bgd_seen](BGdCell.lean#L58) uses the square of a denominator of $y$ to see a given point at every sufficiently late prime. This turns the earlier [all-primes test on a fixed pair](../bsd-general/BUDetect.lean#L21) into a one-prime test with a range check.

[BGdPath](BGdPath.lean#L21) starts with the empty span and empty list of signed marks. Each chosen pair must pass this cell test on **the same grid**, miss all cells already marked, and pass [BUFree](../bsd-general/BUSpan.lean#L41) over the current span. Both the span and the marks change at each step. The path has no supplied length. [bgd_chain](BGdPath.lean#L54) proves that its length is exactly the loss of hits from the grid. Let $a$ be the number still present. [BGdTest](BGdTest.lean#L23) compares

$$
a+J_p(H)=p.
$$

[bgd_one](BGdTest.lean#L58) recovers a selection of length $i$ with those very marks and that very span. [bgd_all](BGdTest.lean#L33) proves the converse outside one finite exception for each fixed selection. Hence [bgd_pick](BGdRank.lean#L22) gives both the one-prime and the eventual formulation. At the first step, [bgd_first](BGdRank.lean#L76) replaces the span comparison entirely by a qualifying pair whose abscissa has a pole at two.

The one-prime implication uses any passing retained grid. That particular prime need not identify the coefficients too. For a fixed selection the proof supplies both comparisons simultaneously on every sufficiently late grid, with an exception set allowed to depend on the selection. The three totals determine the depth. They do not select the marks or their order. The cell test still searches over rational lifts, and the span rule at higher depth still quantifies over closed families.

## A numerical check where the span matters

Take $y^2=x^3-x+1$ at $p=131$. The [finite checks](test_readings.py) give 146 affine hits. Cells 132 and 133 are $(0,1)$ and $(1,1)$. They fix $A=-1,B=1$ within the signed range. The pair $(1/4,7/8)$ reduces to $(33,50)$ in cell 6584. With $d=64$ both readings are 49. Replacing $x$ by $x+131$ keeps the same cell but fails the range check.

| Depth | $H(129),H(130),H(131)$ | $J_{131}(H)$ | Remaining count required |
| --- | --- | ---: | ---: |
| 0 | $2,-20,-57$ | $-15$ | 146 |
| 1 | $-115,-161,-221$ | $-14$ | 145 |
| 2 | $13442,13569,13683$ | $-13$ | 144 |

Removing 132 and 6584 gives $144-13=131$. Yet the tangent $y=1-x/2$ at $(0,1)$ gives $(1/4,7/8)$, with $0+0+1/4=(-1/2)^2$. The second abscissa is already in the first span. This rejects that ordered choice. It says nothing about all possible choices at depth two.

There is also a difference between the positions and the count. In ordinary coordinates $(x,y)\mapsto(4x,8y)$ takes this equation to $Y^2=X^3-16X+64$. At every odd prime the map permutes the grid and multiplies the equation difference by 64. The masks differ by a power of two and both omit two. Thus counting can retain identical signed coefficients while losing the original cell locations. At 131 the two sums of hit indices are 1262023 and 1261885. The scale argument here is explanatory. The Python check compares all nine computed layers through 1000. Neither the argument nor the numerical examples supply premises to Lean.

## The open implication

The [paper's common-span theorem](../../papers/bsd-compact-dual/tex/main.tex#L324) begins with one span. Its [elliptic application](../../papers/bsd-compact-dual/tex/main.tex#L614) invokes agreement at local nodes. Here the same grid and the same signed totals occur in both measurements. The number $J_p(H)$ reads a depth at one prime. The [growth comparison](../bsd-views/BViRead.lean#L23) concerns the levels of $H$ at all sufficiently large returned indices. For each positive magnification $k$ it asks for

$$
k\,|H(r^2)|\le r^4\qquad\text{for every sufficiently large }r.
$$

Already at depth zero the empty selection always passes, so this bound is required for every nonsingular equation. At positive depth one still has to derive the bound from a qualifying selection and recover a qualifying selection from the bound. A unique equation and depth do not establish either implication. [BGdResult](BGdReturn.lean#L24) states the full remaining equivalence with the original quantifiers.

## Verification

Run from the parent directory.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-grids/check_grids.py --build
python3 -B bsd-grids/check_grids.py --replay
python3 -B bsd-grids/check_grids.py --inventory
python3 -B bsd-grids/test_grids.py -v
python3 -B bsd-grids/test_readings.py -v
~~~

[The checker](check_grids.py) compares the input binders, the inherited declaration graph and the individual suppliers of the new results. It checks that the definition of the grid test has no dependency on `BUIndependent`, `BUChain`, `BVPick`, `BORepeat` or `BOFades`. The test uses `BUFree` on the updated span. The numerical identity alone omits this requirement. [The closed instance](BGdModel.lean#L21) uses the existing concrete model separately.

The [fresh replay](../verification/bsd-grids/replay.txt#L6111) rebuilt 1,503 Lean sources. The runner discarded outputs after 13 intermediate guard stops and retried the affected compilations under the same guard. All 34 new theorems and nine definitions reported no axioms. The empty kernel accepted 10,248 declarations and rejected a corrupted copy of `bgd_return`. The [general proof](../verification/bsd-grids/summary.json) uses 6,996 declarations including 5,597 theorems without Lean natural numbers or the field model. Its 82 inherited host declarations, 14 project primitives and 13 generated recursors remain part of the foundation inventory. The closed model uses the existing Lean natural number construction.

Eight evidence tests passed, including a fresh inventory comparison, rejection of an extra premise and checks on required and forbidden dependencies. The five numerical tests and 609 earlier BSD regression tests passed. The datum lock and 134 thermodynamics regression tests passed as well.
