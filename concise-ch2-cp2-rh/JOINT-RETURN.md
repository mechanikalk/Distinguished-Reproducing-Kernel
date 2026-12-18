# One comparison for contact and reading

The earlier selection result used a frame. The archived definition introduces a shift preserving directional agreement and a turn carrying a perpendicular reference to the unit. The copies saved on December 17 at 04:09 and 04:44 CST contain the same `Datum.lean` as the modular base in this package. The old proof answered what follows **given** that input. Recovering the frame from fewer conditions is a separate implication.

[The new forward proof](germ/RHGermSelection.lean#L21) starts with a contact and the single comparison below. It derives symmetry, a unit, a second reference, a displacement and a perpendicular output at every point, and preservation of directional agreement. [Selection](germ/RHGermSelection.lean#L53) then gives both cubic graphs at every unit. [The converse](germ/RHGermReassemble.lean#L80) identifies the normalized solutions. [Existence](germ/RHGermSelection.lean#L94) exhibits one such relation without hypotheses.

## What evaluation means here

Take a binary relation $Q$ with at least one positive entry. Use [directions $A_k$ and agreement](Directions.lean#L11) from (4) and (5). A blank $o$ has no contacts. A unit $e$ satisfies $Q(e,e)$.

* A [paired change](RHRepeatReading.lean#L15) is a pair of total, onto relations $H,G$ acting within directions and preserving and reflecting the contact table between them. These are tests over all such pairs. No particular displacement or turn is supplied.
* Write $(x,y)\approx(k,a)$ for [matching comparisons](RHRepeatReading.lean#L19). In every paired change, applying the first component to the two first inputs gives the same contact answer against the respective second inputs.
* Write $R_z(v,u;a)$ for [reading](RHReadingRaw.lean#L18) the cell $(v,u)$ at row $z$ as $a$. This requires $a\in A_z$ and $(v,u)\approx(z,a)$. The name must be blank or the cell must be detected by at least one paired test.
* Write $(r,k)\simeq(d,o)$ when all predicates invariant under [joint projection](recenter/RHRecenterLink.lean#L21) agree on those pairs. The projections are defined by directions, directional agreement, and contacts at all units. The proof later [identifies the link with equality of differences](recenter/RHRecenterDifference.lean#L73).

For **every** input pair $(e,x)$, find two names $u,v\in A_e$ with $(u,e)\approx(e,v)$. Use the same names for every paired image $(i,j)$ of $(e,x)$ and for all $k,a,r,t$. Require

$$
\begin{aligned}
&Q(k,t)\ \land\ a\in A_k\ \land\ (i,j)\approx(k,a)\\
&\quad\Longleftrightarrow\quad
\exists o,d,z,\quad o\ \text{blank},\quad
(r,k)\simeq(d,o)\simeq(r,z),\quad
Q(t,z)\ \land\ R_z(v,u;a).
\end{aligned}
$$

The returned endpoint $z$ must account for both the reversed contact and the reading. The name $a$ stays fixed. The point $e$ ranges over the whole state, including blank rows. The existence of $u,v$ and the quantified comparison are substantive requirements. They give one precise interpretation of reproduction. Deriving this interpretation from the abstract statement $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ remains open.

## How the implication works

1. [Test the identity change](germ/RHGermEndpoint.lean#L33) at a contact $Q(k,t)$ with $e=x=a=k$. For every start $r$ this yields a link to a blank and shows that $t$ has a live row.
2. [Change only the entering link](germ/RHGermEndpoint.lean#L45) to see that linked endpoints with the same start have identical contact rows. [Pulling the second argument back](germ/RHGermEndpoint.lean#L21) along $G$ transports a reading between such rows without invoking symmetry.
3. [Retrace the first link](germ/RHGermExtract.lean#L21) at $t$ and use the original $Q(k,t)$ at the return. The resulting comparison forces $Q(t,k)$. The same method [proves detection](germ/RHGermExtract.lean#L52) for aligned names at a live reference. This recovers the two initial readings required in [the previous test](UNIT-ROWS.md).
4. [Extract both earlier rules](germ/RHGermExtract.lean#L64). This is the direction needed for motion. [Reassembling the comparison](germ/RHGermReassemble.lean#L22) uses previously derived geometry only in the converse.

At each resulting unit the same equation $a=b(1+z)^3$ supplies both graphs. Distinct names may have identical rows. The [membership proof](germ/RHGermSelection.lean#L36) records the return comparison in each solution. This readback uses a solution already obtained. It does not discharge the input for arbitrary $Q$.

[Finite checks](audit/test_germ_examples.py) compare the joint and earlier rules on every binary relation with zero through three points. They allow multivalued changes. On the one-point table $Q(*,*)$ the boxed point law holds and the identity evaluation leaves every entry unchanged. The displayed comparison fails because its right side needs a blank. This example distinguishes bare equality with unspecified evaluation from the specific operation being studied. It says nothing about a stronger intended evaluation.

## One consequence of the selected exponent

[The diagonal calculation](germ/RHGermDiagonal.lean#L21) gives a common metric determinant and first response determinant $m=t^3$. On the compact face the kernel diagonal is the inverse of $m$. On the other face the diagonal is $m$ itself, on the open ball. The proof works with row equality throughout.

Write $\sigma=+1$ on the compact face and $-1$ on the other. The radial reading gives $q=\sigma s^2$ and $q+t=1$. For $g=1-m$ the [polynomial identity](germ/RHGermPolynomial.lean#L22) gives

$$
g=q(1+t+t^2),\qquad
\sigma g+\sigma s^4(2+t)=3s^2.
$$

For arbitrary axis values $W,A$, form

$$
2E=\sigma g+g^2 W,\qquad R=(2s)^2+s^4 A .
$$

[Lean constructs](germ/RHGermExpansion.lean#L22) the readings and a value $V$ such that

$$
\boxed{8E+s^4 V=3R}.
$$

Indeed, one can take $V=4[\sigma(2+t)-(1+t+t^2)^2 W]+3A$. The formal identity also holds at $s=0$. No division by $s$ occurs. [The final theorem](germ/RHGermClosure.lean#L22) puts this result inside the same two selected graphs.

The [manuscript comparison](verification/germ/comparisons.tsv) records assertion 289 as **partial**. The identity isolates the formal coefficient $3/8$. It still takes a proof to identify $E$ with the specific radial logarithm, identify $R$ with squared geodesic distance, and bound the resulting corrections near the origin. Arbitrary pointwise coefficients can grow without bound. There is no analytic error estimate here.

## Evidence

The [inventory](verification/germ/inventory.tsv) has 22 new theorems and one generated match helper, with no new mathematical definitions. Each theorem's Lean axiom list is empty. [The input inventory](verification/germ/criterion.tsv) traces the six direct definitions and three expanded definitions in the hypothesis. In particular, the paired tests still quantify over motions. [The graph audit](audit/check_germ.py) excludes the solution, membership, recovered sum and the converse from the forward motion proof. It also excludes the archived datum, unique naming and the existence model from the two selection applications.

The [joint replay](verification/germ/totals.json) checked 16,032 declarations with 89 generated recursors and 12,818 theorem statements. It rejected a corrupted existence proof and an incorrect inventory translation. The [scope table](verification/germ/claims.tsv) now links 186 of 198 manuscript assertions to internal work, including partial matches and corrections. Twelve are unmapped. The complete manuscript remains unproved.

Check saved evidence without running Lean from the root of the extracted package.

~~~sh
python3 -B audit/check_germ.py --inventory
python3 -B audit/test_germ.py
python3 -B audit/test_germ_examples.py
~~~
