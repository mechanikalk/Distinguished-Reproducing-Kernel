# Why the silent set matters

This is a mathematical counterexample outside Lean. It addresses the [normalized criterion](silence/RHSilenceCriterion.lean#L20) with the single clause $A_f=\{x:x\text{ is silent on }A_e\}$ removed. It even satisfies the weaker inclusion of $A_f$ in that set. The aim is to test precisely which part of the geometric input carries information.

## A table with extra vertical directions

Start with the complex vector space $\mathbb C^2$, retaining the origin and all points $(a,b)$ with $a\ne0$. Replace the nonzero points of the vertical axis by $(0,b,i)$, where $b\ne0$ and $i$ is a label. Scaling by a nonzero complex number preserves labels. Let $e=(1,0)$ and $f=(0,1,0)$.

We need a conjugate-symmetric table $M$ of nonzero entries on labels, with diagonal and zeroth row equal to 1. For any distinct labels $i,j$ and any nonzero complex $r$, there must be a label $l$ with $M(i,l)/M(j,l)=r$.

Here is an algebraic construction. The labels are finite trees with leaves $0,1$ and nodes $l=[i,j,r]$ with $i\ne j$ and $r\ne0$. Set

$$
(M(i,l),M(j,l))=
\begin{cases}
(r,1)&i\ne0,\\
(1,1/r)&i=0 .
\end{cases}
$$

Use the conjugates for the reverse entries and 1 for every unspecified entry. Each node is strictly larger than either child and has a unique decomposition. Thus the assignments are consistent, and every ratio is attained.

For all pairs except pairs of vertical points use
$B(x,y)=x_1\overline{y_1}+x_2\overline{y_2}$.
For two nonzero vertical points use

$$
B((0,b,i),(0,c,j))=b\bar c M(i,j).
$$

Put $Q(x,y)\iff B(x,y)=1$. The comparison is conjugate symmetric, homogeneous in its first argument and conjugate homogeneous in its second. Every nonzero point has positive diagonal. In particular $Q(e,e)$ and $Q(f,f)$ hold. The point $2e$ contacts $e/2$ but misses itself.

## Directions, projection and contacts

Rows distinguish all points. Equality of rows gives equality of $B$ against every test by rescaling any test with a nonzero reading to a contact. Tests at $e,f$ recover the two coordinates. For coincident vertical coordinates at different labels, use a label with ratio 2 to separate the rows.

Distinct nonzero multiples on one ray have no common contact. Points on distinct rays always have one. For linearly independent coordinate pairs solve the two linear contact equations, using label 0 if the resulting test is vertical. The only remaining case is $(0,b,i),(0,c,j)$ with $i\ne j$. Take a label $l$ with ratio $c/b$ and a test $(0,t,l)$ with $\bar t=1/(bM(i,l))$.

Thus [(4) and (5)](Directions.lean) give exactly the rays through the origin for live references, with different vertical labels defining different rays. The direction at zero is the whole space. For live $k$ agreement is precisely equality of $B(-,k)$, by rescaling the test as above. The projection of $x$ onto the ray of $k$ is $B(x,k)k/B(k,k)$, using the origin for a zero result. At a blank reference, $x$ represents itself. This also establishes point recognition.

## Contact recovery and multiplication

For any live $p$ and $\lambda\ne0$, [the path](incidence/RHIncidencePath.lean#L17) from $p$ to $\lambda p$ acts as $x\mapsto\lambda x$. Indeed in the first shared contact the new test is forced to be $t/\bar\lambda$ on the old test's ray, forcing the intermediate output to be the same multiple of its input. The second contact repeats this argument. Conversely, take an intermediate ray distinct from the rays of $p$ and the live input. Both common tests exist by the preceding calculation. The blank goes to itself. The same test scaling gives [preservation of shared contacts](shared/RHSharedTests.lean#L13). Paths sending $e$ to their axis parameter must have that parameter live and on the ray of $e$. Their products commute.

For a contact $Q(k,x)$ take $v=k/B(k,k)$. Then $v$ contacts $k$ and $x\equiv_k v$. For each live $y\in A_k$ choose a nonzero complex square root $\lambda$ such that $\lambda^2 y=v$. The path from $\lambda y$ to $v$ sends $y$ to $\lambda y$. These are the witnesses for [contact recovery](echo/RHEchoContact.lean#L21). The converse follows by testing at $k$ and using symmetry.

## Exact return at the unit

The unique joint contact of $e$ and $f$ is $d=(1,1)$. The [diagonal reading](diagonal/RHDiagCross.lean#L21) on first-axis values is ordinary addition, since $e,f,d$ see just the coordinates and their sum. All inputs occur, including when the first coordinate is zero. Association follows.

Every $k$ contacting $e$ has the form $(1,z)$. The represented second inputs are the values $a=t\bar z$ with $t$ ranging over the second coordinate on the ray of $f$. For such an input the reading with first argument $e$ at $k$ is $1+t\bar z=1+a$, precisely the reading at $d$. This includes the case $z=0$, where only the zero second input is represented.

Yet the two points $(0,1,0)$ and $(0,1,1)$ agree at both marked directions and differ on some rows. The silent set of $e$ contains **every** vertical label. No live direction contains them all. The direction at the origin contains $e$ too. Hence no choice of second mark makes the silent set a single direction at this $e$. By the full criterion a solution at this first mark is impossible.

The example distinguishes the need for a geometric restriction from a choice of normalization. It makes no claim about dynamics beyond the stated comparison conditions.
