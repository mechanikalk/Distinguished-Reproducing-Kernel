# What freedom forces on both signs of a chord

**[General internal BSD](../bsd-general/BUClaim.lean#L26) remains open.** For a nonsingular equation, a free position cannot have zero ordinate, and its tangent cannot land in its predecessor family. This applies at every step and to every new position in the span. Keeping both signs at every step gives $3^s-1$ distinct signed rational pairs after $s$ free choices. On one prime grid the new marks reduce the remaining count by exactly $2\cdot3^s$. The signed total **plus the rest of its spacing sum** changes by exactly one between adjacent divisor depths. The total alone remains to be controlled.

Start at [BYrCore](BYrDirect.lean#L23) for the line theorem and [BYrJoint](BYrJoint.lean#L23) for the precise order of the choices and the common comparison at a prime. Both [byr_direct](BYrDirect.lean#L53) and [byr_return](BYrReturn.lean#L24) start at the three clauses of [polar_select](../polarization/RHPolarSelection.lean#L46). The latter retains the [earlier results](../bsd-square-mass/README.md). [byr_model](BYrModel.lean#L21) supplies a closed instance.

## Where the restrictions enter

The BSD question chooses short integral equations, the line closure and the signed growth measurement. It remains a choice to ask this question. The argument does not assert that the selection rule itself singles it out. For a given equation the point test and prime grid use the same discrepancy. The [mask](../bsd-general/BUMask.lean), [coefficient and divisor totals](../bsd-general/BUReading.lean#L20) are already fixed up to row agreement. There is no freedom to choose a more favorable sign, total or prime coefficient.

The [manuscript](../../papers/bsd-compact-dual/tex/main.tex#L613) compares two readings of the same local nodes. Its [rank argument](../../papers/bsd-compact-dual/tex/main.tex#L325) refers to one underlying span. In Lean the distinction matters. Membership in a particular closed family keeps the positions in the line calculation. The grid total retains the count of the cells. To use the identification we need to show how the growth test detects the existence of the required span at each depth.

Let $C$ be any [closed family](../bsd-general/BULine.lean) and let $r$ be a live abscissa outside it. Write $C[r]$ for the positions in every closed family containing $C$ and $r$. [BUFree](../bsd-general/BUSpan.lean#L41) requires **every** new $x$ in $C[r]$ to admit some $z$ in $C[x]$ outside $C$ for which $x$ is absent from $C[z]$.

1. [byr_shift](BYrShift.lean#L26) uses a line of slope $m$ through $(x,u),(y,v),(z,t)$. Take the lines from $(r,\rho)$ through $(y,v)$ and from $(r,-\rho)$ through $(z,t)$. Write their slopes as $a,b$ and their third points as $(i,j),(k,l)$. If $r\ne z$, the original triple has at least two distinct positions and the left line has the required contact when all its positions coincide, the three positions $x,i,k$ satisfy the original line rule.
2. The calculation compares the cubic differences at $(y,r)$ and $(y,z)$. Their change is $(z-r)(y+r+z)$. The same change through the ordinates is $(z-r)(m^2-(a-m)(b-m))$. Cancelling $z-r$ gives [$(a-m)(b-m)=x-r$](BYrProduct.lean#L20). Thus [$(a+b-m)^2=x+i+k$](BYrSlope.lean#L23) and [the line](BYrOrd.lean#L59) of slope $a+b-m$ through $(x,-u)$ contains both outputs. These operations use the existing chord readings. No group law on the points is assumed.
3. Suppose $r$ has a zero ordinate or a line at $r,r$ reaches $C$. Consider $C$, $r$ and positions that recover an old position by one line with $r$. [byr_both](BYrContact.lean#L55) shows that either sign then returns to $C$ on that line. [byr_side_step](BYrSide.lean#L47) and [byr_stop](BYrFree.lean#L23) show the whole family is closed. Every new member recovers $r$. This contradicts the witness demanded by freedom at $r$.
4. [byr_every](BYrChain.lean#L23) applies the same argument to each $x$ by [bu_replace](../bsd-general/BUSpan.lean#L46). [byr_chain](BYrChain.lean#L42) excludes a zero ordinate anywhere in any actual independent chain. The proof does not assume decidability of membership in $C$.

The tangent output is proved to lie outside $C$. The original line rule permits three identical abscissas. This result does not claim that every such triple is a tangent or that its output differs from $r$.

## What survives in the same family

Start with the $i$ old signed pairs. Keep them, add both signs at $r$ and take the third intersection with each old pair through each sign. [byr_separate](BYrCollision.lean#L24) proves the two sets of outputs cannot overlap. A shared signed output would put the [actual tangent](BYrTangent.lean#L19) output on a line with two old inputs, hence in $C$. The proof retains the equation of contact even for three coincident positions.

[byr_triple](BYrTriple.lean#L29) gives $i'=3i+2$. [byr_count](BYrCount.lean#L54) therefore gives $i+1=3^s$ starting with the empty chain. [BYrMarks](BYrMarks.lean#L50) imposes no size assumption. [byr_marks](BYrMarks.lean#L62) retains every original choice, pairs opposite ordinates and shows that **each** mark can be included in a selection of length $s$ reaching the same final closed family. The selection may depend on the mark. The number counts signed pairs, and does not count independent directions.

## Where the multiplicity cancels

[byr_next](BYrCount.lean#L21) keeps the old list $G$ and exposes the actual rule producing $H$ from $G$, including $G\subseteq H$. On primes outside one finite exclusion for this adjoining, [byr_change](BYrChange.lean#L32) reads the remaining affine counts $c,d$ on the same grid. With $n=3^s$ the projective count is

$$
N_p=c+n=d+3n,\qquad c=d+2n.
$$

For the original coefficient $F$ and divisor pass $D$, write $T_j(p)$ for the double running sum of $D^j F$ through $p$. Write $S_j(p)$ for the existing [intermediate spacing sum](../bsd-affine/BLCut.lean) over spacings $2,\ldots,p-1$, and $J(p)$ for the double sum of the indices. [bcu_balance](../bsd-cube/BCuBalance.lean) and [byr_increment](BYrIncrement.lean#L31) give

$$
T_j(p)+S_j(p)+N_p=J(p)+j+1,\qquad
T_{j+1}(p)+S_{j+1}(p)=T_j(p)+S_j(p)+1.
$$

The second identity holds for every adjacent pair of depths on the original row. It uses no free choice. Substituting $c+n$ or $d+3n$ leaves the same $N_p$. This explains why counting the marks alone does not isolate a change in $T_j$.

## Two finite checks on $y^2=x^3-7x+10$

The [previous example](../bsd-cube/README.md) used $(-1,4),(3,4),(1,2)$. It gives seven distinct affine marks with one sign per step. The tangent at $(1,2)$ is $y=3-x$. Subtracting its square from the cubic gives $(x-1)^2(x+1)$, so the output $(-1,4)$ is already present. The third step cannot be free. With both signs there are only **20** distinct pairs among the 26 entries.

Here are [exact finite readings](../verification/bsd-chord-return/readings.txt) for $(-3,2),(-2,4),(-1,4)$ at $p=37$, where $N_p=41$. Each row takes the observation depth equal to the number of choices.

| Depth | Marks | Remaining | Prime coefficient | $T$ | $S$ | $T+S$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 40 | −3 | −360 | 9459 | 9099 |
| 1 | 2 | 38 | −2 | −459 | 9559 | 9100 |
| 2 | 8 | 32 | −1 | 274 | 8827 | 9101 |
| 3 | 26 | 14 | 0 | 2402 | 6700 | 9102 |

The [tests](test_chord_return.py) give the **same table** with a different set of marked cells generated entirely from $(1,2)$. At each step take the tangent output and then its chord with the opposite ordinate of the starting point. The first step gives $(9,-26)$ since $y=1-3x$ meets the cubic at $x=-1,1,9$. Repeating that procedure gives a third point in the same original span. All 26 marks separate at 37 even though the second choice is already old. These Python checks illustrate the line rule independently of Lean. They certify no rank or tail limit for the example.

## What remains

The original [bu_step](../bsd-general/BUClaim.lean#L37) still requires the depth-zero bound and, on every actual divisor row, both directions between a free enlargement and eventual smallness of the next signed double sum. That bound concerns $T$ alone at **every sufficiently large index** for each precision. The prime identity measures $T+S$. Even the full two-sign list cannot replace the failed-recovery test. A [workspace search](../verification/bsd-chord-return/search.txt) found one additional file matching the names of the independence and fading tests outside this build. [BMkResult](../bsd-remainders/marks/BMkReturn.lean#L21) includes a free point and a dependent point passing the same count comparison. Its proof is outside this replay. The [statement review](../verification/bsd-chord-return/review.txt) checks the simultaneous restrictions in the existing advancement theorems. Among the statements that first put `BUAdvance` and `BOThin` together, [the four existing proofs](../verification/bsd-chord-return/review.txt#L358) still involve a separate estimate or assume fading inside the conclusion. [The new joint statement](../verification/bsd-chord-return/review.txt#L605) reaches fading through [BCuOutput](../bsd-cube/BCuOutput.lean#L21), which transports a fading test across finite omissions and draws a sign consequence when fading is given. A dependency search cannot exclude further mathematical consequences.

A proof would have to supply the bound at zero, then prove necessity and sufficiency at each successor for that very equation and row. A counterexample would need a nonsingular equation and a depth with opposite outcomes for the two full predicates. A particular dependent list, or a large value at one endpoint, cannot serve as that counterexample.

## Verification

The [guarded build](../verification/bsd-chord-return/build.txt) covers 2,991 sources. The [kernel replay](../verification/bsd-chord-return/replay.txt) checked 7,930 theorems in the general proof without host natural numbers or the concrete field model. With the closed instance it checked 10,371 theorem statements and rejected a corrupted proof. This package adds 22 Lean files containing 43 theorems and nine definitions. [Upstream checks](../verification/bsd-chord-return/upstream.txt) cover the datum lock, thermodynamics and the preceding package.

All [18 tests](../verification/bsd-chord-return/tests.txt) passed, including controls for extra premises, missing proof dependencies, altered statements and the order of shared witnesses. The [inventory](../verification/bsd-chord-return/summary.json) tracks inherited host declarations and recursors. Lean still supplies binding, predicate quantification, reduction and kernel checking. Only the closed instance uses the concrete field model and host natural numbers. The mathematics imports existing local proof modules. Verification uses the prepared compiler and base archive, the local patch and the previous inventories. Neither the Python examples nor the manuscript supply proof data. The [earlier free example](../bsd-grid-split/BYjStart.lean#L23) realizes the first free choice on $y^2=x^3+8$.

Run from the parent directory under the shared process guard. The [checker](check_chord_return.py) pins the prior sources and replay. The [replay driver](replay_checked.py) verifies the compiled objects, the imports and the staging patch before comparing the actual binder domains to the locked datum and replaying the declarations.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-square-mass/test_square_mass.py
python3 -B bsd-chord-return/check_chord_return.py --build
python3 -B bsd-chord-return/replay_checked.py
python3 -B bsd-chord-return/check_chord_return.py --inventory
python3 -B bsd-chord-return/review_chord_return.py
python3 -B bsd-chord-return/test_chord_return.py -v
python3 -B bsd-chord-return/readings.py
~~~
