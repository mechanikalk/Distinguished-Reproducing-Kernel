# Can there be a fifth class?

**Status.** This is a mathematical derivation in ordinary rational coordinates. [BSFour](BSFour.lean) supplies the lower bound in Lean. The [next Lean package](../bsd-four/README.md) proves the upper bound and characterizes the four classes using the recovered arithmetic. The coordinate argument supplies no premise to either proof. The last paragraph on the free rank still uses the ordinary group interpretation.

The two steps use the same small integer, twelve, which [bp_anchor_value](../bsd-points/BPReading.lean) reads at the rational vertical zero. The only obstruction needed after extracting square factors is the existing [descent at three](../bsd-points/BPThree.lean). Clearing a common denominator in
$$
i^2+j^2=3(k^2+l^2)
$$
would give a pair of sums of signed squares excluded by that descent unless all four rationals vanish.

## A common count calculation

Suppose $u>0$ is rational and
$$
m^2=u+h+\frac{c}{u},\qquad h\in\mathbb Z,\quad c\in\{12,-12\},\quad m\in\mathbb Q.
$$
Then $u=d w^2$ for $d\in\{1,2,3,6\}$ and $w\ne0$ rational.

Write $u=A/B$ with coprime positive counts. The count $H=A^2+hAB+cB^2=ABm^2$ is nonnegative. Let $g=\gcd(AB,H)$. Since $H$ reduces to $A^2$ modulo $B$, the counts $g,B$ are coprime. Thus $g$ divides $A$, and the expression for $H$ shows that $g$ divides $cB^2$. Hence $g$ divides twelve. Now $AB/g$ and $H/g$ are coprime with product $(ABm/g)^2$. A rational square root of a count is integral, since any prime in its reduced denominator would also divide its numerator. Therefore $AB/g=k^2$ for a count $k$. When $H=0$, the same conclusion holds since $AB/g=1$. It follows that $u=g(k/B)^2$. Absorbing factors of four gives the stated choices for $d$.

The relevant existing proofs are [scaled gcd and Euclid's lemma](../number-theory/CountEuclid.lean) and [extraction from a coprime product](../odd-perfect-landau/OPGapSquarePart.lean). The latter belongs to a separate branch. [bf_count](../bsd-four/BFCount.lean) avoids that dependency by reducing the rational slope first and extracting its squared denominator with the scaled gcd property.

## First use of twelve

At a rational point of $Y^2=x^3+8$, put $r=x+2$ and $b=x-1$. Then $Y^2=r(b^2+3)$, so $r$ is nonnegative. Zero gives the anchor $W=(-2,0)$. Otherwise the slope $m=Y/r$ of the line through $W$ gives
$$
m^2=r-6+12/r.
$$
The partner on that line has distance $12/r$ by [bp_anchor](../bsd-points/BPAnchor.lean). The count calculation leaves four candidates. If $r=6w^2$, its partner has distance $2(1/w)^2$. It thus suffices to exclude $r=2w^2$. Substitution gives
$$
(mw)^2+(w^2)^2=3\big((w^2-1)^2+1\big),
$$
which the descent at three excludes. Consequently the two distances are a square and three times a square, in some order.

## Second use of twelve

Start with the member of the pair with $r=s^2$. The [trace criterion](../bsd-points/BPFilter.lean) supplies $B^2=b^2+3$. Choose $B>0$ and put $R=2(b+B)>0$, the value in the [second square test](../bsd-contact/BCNecessary.lean). Multiplication by $2(b-B)$ gives $-12$, so
$$
(2s)^2=R+12-12/R.
$$
The same four candidates apply to $R$. Write $m=2s$ in this step. Both unwanted cases contradict the same descent.

| Candidate | Consequence |
|---|---|
| $R=2w^2$ | $(mw)^2+(w^2-3)^2=3(w^2+1)^2$ |
| $R=3w^2$ | $(mw)^2+2^2=3((w^2)^2+(2w)^2)$ |

In the last row the right side is live since $w\ne0$. Thus $R$ is a square or six times a square.

## Recover the comparison

Let $a^2=-3$ and $D_a(x)=b+a$. The same value $R$ satisfies
$$
(R/2+a)^2=R D_a(x).
$$
If $R$ is a square, the point is in the tangent class. If $R$ is six times a square, compare with $(2,4)$, where $B=2$ and $R=6$. The product $D_a(x)D_a(2)$ is a square of a rational combination of $1,a$ by the displayed identity. This gives exactly the two candidates for square distance.

Write $x'$ for the partner of $x$ through the anchor. The [line product](BSClasses.lean) makes $D_a(-2)D_a(x)D_a(x')$ a nonzero square. If $x$ is in the tangent class then $x'$ agrees with $-2$. If $x$ agrees with $2$, multiply by the corresponding product on the line through $-2,2,1$ and cancel the common squares. Then $x'$ agrees with $1$. This covers the case of three times a square. Together with the anchor itself, all rational points are accounted for. The lower bound distinguishes all four candidates.

## Check the incidence interpretation directly over the rationals

For the coordinate argument we can verify the needed incidence statements without assuming a translation theorem between Lean rows and $\mathbb Q$. Work with $a^2=-3$ and rational combinations of $1,a$. Substituting the line $Y=m(Z+2)+d$ into the curve gives a monic cubic. Evaluating its factorization at $Z=1-a$ gives the line product in [BSLine](BSClasses.lean), including repeated roots. Thus any finite tangent has a third abscissa $x$ with $D_a(x)$ square.

Conversely, write $D_a(x)=(u+va)^2$. Then $2uv=1$, $b=u^2-3v^2$ and $B=u^2+3v^2$ has $B^2=b^2+3$. In particular $x\ne-2$ since twelve is not a rational square. Put
$$
t=Y/B,\quad m=2u-t,\quad X=(m^2-x)/2,\quad d=(X+2)t.
$$
One has $t^2=x+2$ and $X+2=B-mt$. The monic cubics $Z^3+8-(m(Z+2)+d)^2$ and $(Z-X)^2(Z-x)$ have equal quadratic coefficients. They agree at $Z=x$ because the line gives $t(mt+X+2)=Y$. They also agree at $Z=-2$ because $d^2=(X+2)^2(x+2)$. Their difference has degree at most one, so these two evaluations force equality. This recovers the rational tangent at $X$.

The four classes are distinct over the rationals as well. The norms of $D_a(1)$ and $D_a(-2)$ are three and twelve. Neither can be a square. At $x=2$ the positive $B$ would be two, giving $(2u)^2=2(b+B)=6$, also impossible. The line $Y=Z+2$ makes the product of all three a square, so no pair agrees. The fourth class is witnessed by $D_a(-7/4)=(1/2+a)^2$ at the point $(-7/4,13/8)$.

## What this identification would give

Under the usual chord and tangent group law on the smooth projective curve with infinity as origin, [BSRelated](BSRelation.lean) means equality in $E(\mathbb Q)/2E(\mathbb Q)$. For distinct abscissas the third point is $-(P+Q)$. Having its abscissa arise from a finite rational tangent says $P+Q$ is a double, equivalently $P-Q$ is a double. For equal abscissas $P=\pm Q$ and the same conclusion holds. The zero class has affine representatives, for instance the third intersection of the tangent at $(1,3)$.

There is exactly one nonidentity rational point killed by two, since $-2$ is the only rational root of the cubic. Under [Mordell's finite generation theorem](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf), the free part contributes $2^r$ classes, and the finite torsion part contributes exactly two by counting the kernel of doubling. Thus four classes give $r=1$ in this ordinary interpretation. The group law and finite generation in this paragraph are external to the Lean result. The argument concerns one cubic and gives no identification of the analytic order.
