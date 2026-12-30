# From binary answers to generation by lines

**Status.** This is a proposed descent in coordinates. The height estimates, induction and generation theorem below have not been checked in Lean. They supply no premise to [bj_return](BJReturn.lean). The purpose is to test whether the one surviving binary answer accounts for actual generation on this member.

## The question in the datum

Take a predicate on the rational abscissa rows of $Y^2=x^3+8$. Require stability under row agreement. If it accepts two rows, require it to accept any rational third abscissa from [BJThird](BJRule.lean) with either choice of input ordinates, including a finite tangent. Does acceptance of $W=(-2,0)$ and $G=(2,4)$ force acceptance of every rational point?

The anchor alone is closed. It has no finite tangent by [bp_contact_live](../bsd-points/BPTangent.lean). The two proposed inputs already give $E=(1,3)$ on their common line. [BPVisit](../bsd-points/BPVisit.lean) from $E$ reaches abscissas outside every finite list by the [existing argument](../bsd-points/README.md). The missing assertion is coverage.

## Use both directions of the anchor exchange

For a point away from $W$, write $r=x+2$, and let $m=Y/r$ be its anchor slope. The [second distance](../bsd-four/BFPartner.lean) $t$ satisfies
$$
rt=12,\qquad r+t=m^2+6.
$$
Exactly one of the two distances is a rational square. Reversing the same chord recovers one abscissa from the other and $W$. It therefore suffices to work with positive square distances.

There is a second use of this exchange. Let $h$ be the tangent slope and $r'$ the distance of its third point. By the [first change](../bsd-points/BPContact.lean) and [weight identity](../bsd-points/BPReading.lean),
$$
2hm=m^2+2(r-3),\qquad 2m(m-h)=t-r.
$$
The tangent intercept on the anchor vertical is $r(m-h)$. The product part of [BPThird](../bsd-points/BPThird.lean) then gives
$$
r'=(m-h)^2,\qquad 4m^2r'=(t-r)^2.
$$
The last expression is symmetric on the anchor chord. Both points have live ordinate, so both admit a tangent. This would let us choose a source on the square side for every contact residual. This symmetry is the first target for a Lean proof.

There is a shorter way to test this symmetry using the signed root already constructed in [bc_ratio](../bsd-contact/BCNecessary.lean). Write $X$ for the tangent residual abscissa. The tangent intercept divided by $r$ is a signed $u$ with $u^2=X+2$ and $h+u=m$. Put $a=x-1$ and $b=x_{\rm partner}-1$. The two residual sums give $h^2=2a+u^2$ and $m^2=a+b$. Distributing twice gives
$$
hm=2a+um,\qquad m^2=hm+um,\qquad a+2um=b.
$$
Exchanging the inputs reverses the last difference and hence the sign of $u$, with no change to $u^2$. This argument only needs the two sums, the intercept product and cancellation.

There is also a test for the converse. In [bc_step](../bsd-contact/BCStep.lean) the root $l=h+u$ is now the actual anchor slope. Its square is $2((X-1)+B)$, where $B^2=(X-1)^2+3$. Only one sign of $B$ allows a rational square, because the two candidates for the square have product $-12$. So the residual would fix $m^2$. The sum and product of the two original distances would then be fixed, giving at most two source abscissas. The [coordinate tests](test_lines.py) check this prediction and the descent below on the sample. They supply no Lean proof.

## A decreasing count

On the square side put $r=(a/b)^2$ with $a,b$ positive coprime counts. The trace is a rational square by [bp_filter](../bsd-points/BPFilter.lean), so there is a positive $C$ with
$$
C^2=a^4-6a^2b^2+12b^4=(a^2-3b^2)^2+3b^4.
$$
To see that $C$ is a count, reduce the rational square root and cancel its denominator using coprimality. Use $H=\max(a,2b)$ as a proposed induction measure. This choice is for the proof of descent and is absent from the generation question.

For a square-side source $Q$ with tangent residual $D$, the symmetric identity gives
$$
\sqrt{r_D}=\frac{|a^4-12b^4|}{2abC}.
$$
Here $m^2=C^2/(a^2b^2)$. The numerator cannot vanish, since it would make $12$ a rational square. The terms on the right have gcd at most four.

* If $3$ divides $a$, the equation for $C$ gives $3\mid C$ and then $9\mid 3b^4$, contrary to coprimality.
* An odd common prime cannot divide $a$ or $b$, hence divides $C$ and differs from three. Subtracting $C^2$ from $a^4-12b^4$ shows it divides $a^2-4b^2$. Now $4C^2=a^4+3(a^2-4b^2)^2$ forces it to divide $a$.
* For odd $a$ the numerator is odd. For even $a$, $b$ is odd and the numerator divided by four is odd.

Before reduction, $\max(|a^4-12b^4|,4abC)>H^4/2$. If $a\le 2b$ and $a^2<2b^2$, the first term exceeds $8b^4$. Otherwise in that range $(4abC)^2\ge96b^8$. If $2b\le a<4b$, use $2C\ge a^2$ in the second term. For $a\ge4b$, the first term exceeds $a^4/2$. Thus
$$
H(D)>H(Q)^4/8.
$$

Now fix a square-side target $P$. The [classification](../bsd-four/BFTable.lean) leaves two cases.

1. If $P$ is a contact residual, put $D=P$.
2. Otherwise $P$ agrees with $G$. When their abscissas agree, $P$ is already covered. Else take the chord from $G$ with the ordinate $aC/b^3$ on $P$. Its third point $D$ is a contact residual by [BSLine](../bsd-split/BSClasses.lean). Its intercept and the product of distances give
   $$
   \sqrt{r_D}=\frac{2|ab-C|}{|a^2-4b^2|}.
   $$
   Since $C\le H(P)^2$ and $ab\le H(P)^2$, this gives $H(D)\le 2H(P)^2$. The estimate on $C$ follows by separating $a\le2b$ and $a\ge2b$ in its square identity. Reversal of the chord with $G$ recovers $P$, since $G$ itself is excluded from the contact class.

In either case a square-side source $Q$ would satisfy $H(Q)^4<16H(P)^2$. For $H(P)\ge4$ this strictly decreases the count. Below four, $b=1$ and odd $a$ gives $C^2=3$ modulo four. This leaves only $a=2$, the row of $G$. Induction followed by the anchor exchange would prove coverage.

## What the conclusion would mean

The proposed property only quantifies over predicates closed under existing line observations. No group operation, height pairing or outside generation axiom occurs in it. Under the ordinary elliptic group interpretation, generation by an order-two point and one additional point together with infinitude would give free rank one. That use of the group interpretation is separate. Even full coverage on this member would still require an identification of the central analytic order on the same member.
