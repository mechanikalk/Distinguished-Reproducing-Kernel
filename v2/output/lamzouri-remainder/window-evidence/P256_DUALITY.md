# P-256, its quadratic twist and the third harmonic

**The order-three symmetry acts on an ordered pair of points.** On a single point, the two other horizontal intersections have a canonical sum and a difference defined up to sign. The sum gives ordinary negation. The abscissa of the difference gives an exact rule for moving between the curve and its twist.

The general genus-three construction appears in [Novoselov, §1](https://arxiv.org/pdf/1902.05992#page=3). The results here specialize it to P-256 and check the identities below. No priority claim is intended.

## The two signs

Work over the [P-256 prime field](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21). Put
\[
D_3(x)=x^3-3x,\quad f(x)=D_3(x)+b,\quad
e(x)=\chi(f(x)),\quad s(x)=\chi(x^2-4)
\]
with \(\chi\) the quadratic character. Since \(p\equiv7\bmod12\), \(-1\) is a nonsquare and \(-3\) is a square. Use the same x-axis for \(E:y^2=f(x)\) and its twist \(T:-y^2=f(x)\).

* The sign \(e\) tells which curve admits an ordinate. It is always \(+1\) or \(-1\).
* The sign \(s\) tells whether \(z+z^{-1}=x\) splits over the base field. It vanishes only at \(x=\pm2\).

The first assertion has a proof independent of the published point count. If \(f(x)=0\), set \(a=-x\). Then \(D_3(a)=b\). Because \(b\pm2\) are nonsquares, the factorizations \(D_3(a)\pm2=(a\pm2)(a\mp1)^2\) make \(a\pm2\) nonsquares as well. Thus \(a=z+z^{-1}\) has a base-field lift. Fermat forces \(D_{(p-1)/3}(b)=2\), contradicting the certified value \(-1\). See [PrimeP256NoRoot.lean](PrimeP256NoRoot.lean).

## Where the rotation lives

Take \(P=(x,y)\) on \(E\). The other two intersections of \(Y=y\) with the cubic, counted with multiplicity, are \(Q=(u,y)\) and \(R=(v,y)\), where
\[
u,v=\frac{-x\pm\sqrt{3(4-x^2)}}2,\qquad
u+v=-x,\qquad Q+R=-P.
\]
This follows by factoring \(f(X)-f(x)\) and applying the chord law. The square root is a choice of ordering. Since \(-3\) is a square, its existence is governed by \(s(x)\).

On \(E\times E\) the additive automorphism
\[
A(P,Q)=(Q,-P-Q)
\]
satisfies \(A^3=I\) and \(I+A+A^2=0\). On ordered horizontal sections it rotates \((P,Q,R)\). Reversing the order of the last two roots conjugates the rotation to its inverse. This product automorphism is available for every abelian group. Its realization by these particular horizontal sections is the link to P-256.

At the generator the two possible second points have different abscissas. Even prescribing a choice at each split input separately fails. Both \(G\) and \(2G\) have three distinct rational horizontal intersections. Neither alternative point at \(G\) doubles to an alternative abscissa at \(2G\), even allowing independent choices of ordinate sign. This contradicts additivity. At \(x=8\) the two partners do not even exist over the base field.

Lean checks [the chord law](PrimeHorizontalTrace.lean), [the rotation and its projection](PrimeOrientedTriple.lean) and [the impossibility of an additive choice](PrimeHorizontalSelector.lean).

## The difference detects the twist

Away from \(x=\pm2\), the slope used for \(Q-R\) is \(2y/(u-v)\). Squaring removes the sign ambiguity. This gives a rational function different from \(D_3\),
\[
L(x)=x(Q-R)=x+\frac{4f(x)}{3(4-x^2)}
              =\frac{x^3+4b}{3(4-x^2)}.
\]
It satisfies
\[
3(4-x^2)f(L(x))=(2L(x)+x)^2 f(x).
\]
The factor \(2L(x)+x\) cannot vanish because \(f\) has no base-field root. Taking characters proves
\[
\boxed{ e(L(x))=s(x)e(x). }
\]

There is a geometric explanation. When the two partners are rational, Frobenius fixes their difference. When they are conjugate, Frobenius negates their difference. The latter points correspond to the twist. The character formula also applies when the input starts on the twist.

| Input x | Starting curve | Reciprocal roots | Curve at \(L(x)\) |
|---:|---|---|---|
| 6 | P-256 | split | P-256 |
| 8 | P-256 | nonsplit | twist |
| 3 | twist | split | twist |
| 488 | twist | nonsplit | P-256 |

These are four independent inputs. In particular \(D_3(8)=488\) while \(L(8)\ne488\).

The number of **inputs** changing sides is exactly \((p-1)/2\). The number staying on the same side is \((p-3)/2\). Together these account for all \(p-2\) nonpole inputs across both curves. To see this, the permutation \(x\mapsto1-4/(x+2)\), extended by assigning the value 1 at \(-2\), has character sum zero. Away from \(-2\) its character equals \(s(x)\). Thus \(\sum_x s(x)=-1\).

For \(x_{j+1}=L(x_j)\), each pole-free segment obeys
\[
e(x_k)=e(x_0)\prod_{j=0}^{k-1}s(x_j).
\]
Every closed affine orbit has an even number of switches. There are no finite nonpole fixed points because \(L(x)-x\) has numerator \(4f(x)\). No claim is made that every orbit avoids the poles.

Lean checks [the difference and sign law](PrimeTwistTransition.lean), [the count](PrimeTransitionCount.lean) and [the four examples, fixed points and returns](PrimeTransitionChecks.lean). It also proves that no function from the P-256 point set to itself can implement this abscissa rule on all its nonpole inputs.

## Why the larger curve has two copies of E

The substitution \(x=z+z^{-1},\ y=w/z^2\) leads to the genus-three curve
\[
C:w^2=z^7+bz^4+z.
\]
For a primitive cube root \(\zeta\), rotating \((z,w)\) to \((\zeta z,\zeta^2 w)\) keeps \(y\) fixed and cycles the three abscissas. The quotient via \((u,v)=(z^3,zw)\) is the elliptic curve
\[
B:v^2=u^3+bu^2+u.
\]
Here \(B\) is a separate companion curve. Its cubic has three distinct rational roots. Both \(E\) and \(T\) have odd order, so \(B\) cannot be isogenous over the base field to either.

Since \(p\equiv1\bmod6\), the [genus-three decomposition theorem](https://www.mathnet.ru/links/05ca7bb5107d7150c017eadd8aac1c1a/pdma402.pdf#page=3) gives
\[
\operatorname{Jac}(C)\sim_{\mathbb F_p} E^2\times B.
\]
This is an isogeny statement. It explains why the order-three action can mix two copies of \(E\). The [affine equations, companion roots and commuting projections](PrimeReciprocalCover.lean) are checked in Lean. The Jacobian decomposition uses the cited theorem.

### Directional counts from the decomposition

This subsection is a mathematical derivation beyond the Lean count. Let \(t=p+1-\#E\) and \(t_B=p+1-\#B\). The decomposition gives \(\#C=p+1-2t-t_B\). Counting on the reciprocal projection instead gives
\[
\#C=2+\sum_x(1+s(x))(1+e(x)).
\]
The two extra points are over \(z=0,\infty\). Hence \(\sum_x s(x)e(x)=-t-t_B\). At both poles \(e=-1\). Expanding the sign indicators over the remaining domain gives the following counts of x-inputs.

| From | To P-256 | To twist |
|---|---:|---:|
| P-256 | \((p-1-2t-t_B)/4\) | \((p+1+t_B)/4\) |
| Twist | \((p-3-t_B)/4\) | \((p-5+2t+t_B)/4\) |

The exact value of \(t_B\) for this P-256 companion was not computed. The two off-diagonal counts add to the Lean-proved total without that input.

## Implications for endomorphisms

Frobenius on the quadratic extension separates the original curve and the twist into the plus and minus subgroups. Their rational group orders \(p+1-t\) and \(p+1+t\) are coprime for the published P-256 parameters. Any group homomorphism between them has image order dividing both and is therefore zero. In particular, the product of these two different groups admits no off-diagonal additive maps. The product \(E\times E\) above has two identical factors.

Changing the sign of \(t\) replaces the norm \(u^2+tuv+pv^2\) by its reflection under \(u\mapsto -u\), leaving its sharp minimum outside \(v=0\) unchanged. [PrimeTwistSplitting.lean](PrimeTwistSplitting.lean) proves the numerical statements, the abstract splitting for odd-order groups and the group consequences with the order hypotheses explicit. The actual point counts and the geometric interpretation of Frobenius come from [NIST's domain parameters](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21) and [standard elliptic-curve theory](https://math.mit.edu/classes/18.783/2015/LectureNotes8.pdf#page=1).

## Reproduce

The standalone project pins Lean and Mathlib to v4.29.1. From the unpacked project directory run

~~~sh
lake exe cache get
lake build
python3 -B check_p256_duality.py
~~~

The Python script independently checks the four P-256 examples and exhaustively tests the sign law and directional counts on smaller fields. It covers all 894 qualifying coefficients in the 24 tested prime fields below 500 with \(p\equiv7\bmod12\), both offset signs negative and a root-free cubic, for 292,674 nonpole inputs. The P-256 universal statements are Lean proofs, independent of this sampling.

