# Projecting the genus-three rotation onto P-256

There are three distinct questions. The first asks whether a point of P-256 determines its rotated image independently of how it was lifted. The second fixes a lift in advance. The third tests the equations only on rational points.

| Question | Answer |
|---|---|
| Can a nonzero algebraic projection \(q:J\to E\) satisfy \(q\rho=\varphi q\)? | No, even over the algebraic closure and even with rational isogeny coefficients. |
| Can \(q\rho q^\dagger\) be an endomorphism outside the integer subring? | Yes. It already uses complex multiplication in the coefficients of \(q\). Its smallest possible degree in this family is \(M^2+10M-2\). |
| Can the projected rotation act on \(E(\mathbb F_p)\)? | Yes. There are precisely two directions up to scalar. Each gives ordinary scalar multiplication of order three on this finite group. |

Here \(E\) denotes P-256. Its Frobenius is \(\pi\), its prime order is \(n\), and \(t=p+1-n\). Write \(D=4p-t^2>0\) and \(M=(D+1)/4\). The [published parameters](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21) give \(p\equiv1\bmod 6\), \(n\equiv1\bmod3\), and \(t\) odd.

## 1. The projection equations

Consider the smooth projective model of \(C:w^2=z^7+bz^4+z\), its Jacobian \(J\), and \(B:v^2=u^3+bu^2+u\). The \(b\) in these equations is the P-256 coefficient. Let \(\zeta\) be a primitive cube root in the coordinate field and let \(\rho\) denote both the rotation \((z,w)\mapsto(\zeta z,\zeta^2 w)\) and its pushforward on \(J\). The maps
\[
 f_i(z,w)=\left(\zeta^i z+\frac1{\zeta^i z},\frac w{z^2}\right),
 \qquad h(z,w)=(z^3,zw)
\]
go to \(E\) and \(B\), respectively. Indices are taken modulo three. The general decomposition \(J\sim E^2\times B\) is known. See [Novoselov, §1](https://arxiv.org/pdf/1902.05992#page=3) and [the explicit genus-three theorem](https://www.mathnet.ru/links/05ca7bb5107d7150c017eadd8aac1c1a/pdma402.pdf#page=3).

Put \(q_i=(f_i)_*\), \(i_i=f_i^*\), \(g=h_*\), \(j=h^*\). Three points with the same ordinate sum to the identity on \(E\). Consequently
\[
 q_0+q_1+q_2=0,\qquad q_0\rho=q_1,\qquad q_1\rho=-q_0-q_1.
\]
The rotation on the pair of images is \(A(P,Q)=(Q,-P-Q)\).

The degree-two maps satisfy \(q_i i_i=[2]\). For the involution \(\sigma(z,w)=(z^{-1},w/z^4)\), the divisor identity \(i_0 q_0=1+\sigma_*\) gives
\[
 q_1 i_0 q_0=q_1+q_2=-q_0.
\]
Surjectivity of \(q_0\) and symmetry give \(q_i i_j=[-1]\) for \(i\ne j\). Thus the pairing of the two pushforwards and pullbacks is
\[
 G=\begin{pmatrix}2&-1\\-1&2\end{pmatrix}.
\]
For the cyclic degree-three quotient, \(gj=[3]\) and \(jg=1+\rho+\rho^2\). These identities follow by summing a point's orbit with ramification multiplicities. The usual [norm and pullback law](https://stacks.math.columbia.edu/tag/0BCX) gives the degree identities. The pullback is the polarized dual of pushforward under the canonical principal polarizations, by [Jacobian autoduality](https://www.jmilne.org/math/articles/1986c.pdf#page=22).

## 2. Why the two projections cover every algebraic possibility

The following geometric arguments supply the hypotheses of the Lean files.

**The companion embeds.** Work over the algebraic closure. The cyclic cover \(h\) is totally ramified at \(P_0=(0,0)\) and \(P_\infty\), its only fixed points. If \(h^*D_0=\operatorname{div}(F)\), the quotient \(\rho^*F/F\) is constant. At \(P_0\), the uniformizer \(w\) is multiplied by \(\zeta^2\) and the valuation of \(F\) is divisible by three. The leading term forces this constant to be one. Hence \(F\) comes from \(B\), and \(D_0\) is principal. Since \(gj=[3]\) and \(p\ne3\), this also gives injectivity on group schemes.

**Fixed classes come from the companion.** For a fixed divisor class choose a degree-zero representative \(D_0\). Write \(\rho^*D_0-D_0=\operatorname{div}(F)\). The norm of \(F\) is constant. Rescale \(F\) to norm one and use [cyclic Hilbert 90](https://math.mit.edu/~hrm/palestine/weibel/06-group_homology_and_cohomology.pdf#page=17) to obtain an invariant representative. Its free orbits are pullbacks. Subtracting pullbacks of degree-zero divisors leaves a multiple of \(P_0-P_\infty\). Twice this difference is principal by the divisor of \(z\), and three times the difference is pulled back from \(B\). Thus \(J^\rho=j(B)\) on geometric points.

**The exact quotient.** If \(q_0 X=q_1 X=0\), the two corresponding deck reflections both act as negation on \(X\). Their product fixes \(X\), so \(X\in j(B)\). Conversely \(q_i j=0\) follows by applying \(q_i\) to \(jg\) and using surjectivity of \(g\). Finally \((q_0,q_1)\circ(i_0,i_1)\) has matrix \(G\), of determinant three, so it is surjective and separable. This also ensures the joint projection has smooth kernel. We obtain
\[
 \boxed{J/j(B)\simeq E\times E.}
\]

**The integral gluing.** The kernel of \((X,Y,Z)\mapsto i_0X+i_1Y+jZ\) on \(E^2\times B\) consists precisely of
\[
 (T,-T,\theta T),\qquad T\in E[3],\qquad j\theta T=i_1T-i_0T .
\]
Indeed \(G\) forces \(Y=-X\) and \(3X=0\), and the joint kernel gives a unique partner. If \(i_1T=i_0T\), this class is fixed because \(\rho i_1=i_0\). Applying \(q_1\) to the class then gives \(-T=0\). Hence \(\theta\) is injective and is an isomorphism on geometric 3-torsion, since both groups have nine elements. The addition map has degree nine. This shared torsion has no nonidentity point in \(E(\mathbb F_p)\), whose order is prime to three.

**No hidden map from the companion.** The curve \(B\) has rational 2-torsion at \((0,0)\), so its trace is even. The trace of \(E\) is odd. To exclude an isogeny over an extension as well, suppose \(u:E\to B\) is a geometric isogeny defined over \(\mathbb F_{p^m}\). Let \(\gamma\) act on its coefficients by Frobenius. Then \(u^{-1}\gamma(u)\) lies in \(K=\operatorname{End}^0(E)=\mathbb Q(\pi)\), using an inverse up to isogeny. This [ordinary endomorphism field](https://math.mit.edu/classes/18.783/2022/LectureSlides13.pdf#page=6) is fixed by \(\gamma\), so the element has m-th power one. The [CM discriminant](https://safecurves.cr.yp.to/disc.html) is \(-D\), with 5 occurring exactly once. The field is neither \(\mathbb Q(i)\) nor \(\mathbb Q(\sqrt{-3})\), so its only roots of unity are \(\pm1\). Thus \(\pi_Bu=\gamma(u)\pi=\pm u\pi\), making the traces equal up to sign. This contradicts parity. By duality, every map \(J\to E\) kills \(j(B)\).

It follows that every algebraic group projection is \(q=a q_0+c q_1\) with \(a,c\in\operatorname{End}(E)\). Allowing translations does not change the linear part. A rational map between abelian varieties extends to a translated homomorphism by [Milne's theorem on rational maps](https://www.jmilne.org/math/CourseNotes/AV110.pdf#page=20).

## 3. The obstruction to a genuine induced rotation

For a proposed endomorphism \(\varphi\), the equation \(q\rho=\varphi q\) means every lift of each input gives the same output. Comparing the two row coefficients gives
\[
 (-c,a-c)=(\varphi a,\varphi c).
\]
A nonzero row therefore requires \(c=-\varphi a\) and \(\varphi^2+\varphi+1=0\). Equivalently, the trace operator \(1+\rho+\rho^2=jg\) kills every projection to \(E\). This latter proof needs no choice of basis or division by an isogeny.

The polynomial has no root in \(K\). A root would give a square root of \(-3\) in \(\mathbb Q(\sqrt{-D})\), forcing \(3D\) to be a rational square and hence an integer square. Lean checks the nonsquare and the entire rational-coefficient obstruction. It follows that \(q,q\rho\) are linearly independent over \(K\) for every nonzero \(q\). Reversing the rotation gives the same conclusion.

One concrete test uses the projection \(q_0\). Both \(-i_1\) and \(i_0+i_1\) lift \(P\) to a point projecting to \(P\). After the rotation they project to \(-2P\) and \(P\), respectively. In particular, a recipe that selects a lift can easily produce an endomorphism that depends on the recipe.

## 4. What a different choice of projection can produce

Use the polarized dual \(q^\dagger=i_0\bar a+i_1\bar c\) as the lift. Define
\[
 d=qq^\dagger=N(a)+N(c)+N(a-c), \qquad S=q\rho q^\dagger.
\]
The integer \(d\) is also the degree of the corresponding map from \(C\) to \(E\). From the Gram matrix,
\[
 S=-N(a)-N(c)+2a\bar c-c\bar a,\qquad
 2S=-d+3(a\bar c-c\bar a).
\]
For integer coefficients this gives \(S=[-(a^2-ac+c^2)]\) and \(d=2(a^2-ac+c^2)\). Using a dual lift can therefore give \([-3]\), for example with \((a,c)=(1,-1)\). With the normalized lift \(q^\dagger/d\), all integer rows give \(-1/2\) in the rational endomorphism algebra.

The field discriminant equals the discriminant of the order generated by Frobenius, so \(\operatorname{End}(E)=\mathbb Z[\pi]\). This uses the [classification of ordinary endomorphism rings](https://math.mit.edu/classes/18.783/2021/LectureNotes13.pdf#page=3) and the [published fundamental discriminant](https://safecurves.cr.yp.to/disc.html). Write \(a=u+v\pi,\ c=w+s\pi\) and \(k=vw-us\). Lean proves
\[
 4N(S)=d^2+9Dk^2,\qquad
 d^2-N(S)=3N(a^2-ac+c^2)>0
\]
for every nonzero row. Even with complex multiplication, \(S/d\) has norm strictly below one. It cannot have order three.

The coefficient of \(\pi\) in \(S\) is \(3k\). When \(k\ne0\), all of \(a,c,a-c\) are nonzero and at least two are outside \(\mathbb Z\). The [previous sharp norm bound](PrimeEndomorphismP256.lean) gives \(d\ge2M+1\). Thus
\[
 \boxed{\deg S=N(S)\ge M^2+10M-2.}
\]
Equality occurs at \(a=1\) and \(c=\omega=\pi-[(t-1)/2]\). Both \(\omega\) and \(1-\omega\) have norm \(M\). The explicit endomorphism is
\[
 S=[1-M]-[3]\omega .
\]
Its degree is a 512-bit integer. This minimum applies only to the noninteger outputs of \(q\rho q^\dagger\) for integral algebraic projections. It gives no running-time bound. Frobenius acts as the identity on rational points, where this example reduces to an ordinary scalar whose cube is not one modulo \(n\).

## 5. The finite-point exception

Let \(r\) be an integer and \(q_r=q_0-[r]q_1\). There is an exact identity of algebraic maps
\[
 q_r\rho-[r]q_r=[r^2+r+1]q_1.
\]
On rational points the right side vanishes exactly when \(r^2+r+1\equiv0\pmod n\). There are two roots in the scalar field because \(n\) is prime and \(n\equiv1\bmod3\).

To check that these account for all possibilities, note first that the companion order is positive, even and less than \(2n\) by [Hasse's bound](https://math.mit.edu/classes/18.783/2015/LectureNotes8.pdf#page=1), hence prime to \(n\). All group maps to the P-256 point group kill the companion. The joint projection reaches every pair of rational points because \(G\) has determinant three, which is invertible modulo \(n\). The target is cyclic, so every additive projection has a scalar row. Any function induced through a surjective additive projection is automatically additive, and hence a scalar. The row test now gives exactly the two directions above up to scaling. This recovers the scalar that was already used to specify the projection.

## 6. What is checked in Lean

The distinction between the geometric inputs and the verified deductions is essential. The project does not construct a genus-three Jacobian in Lean. Sections 1 and 2 supply the geometric identities and the determination of the endomorphism ring. The formalization explicitly assumes the applicable identities, group orders and module structures. The NIST order's primality is an input to the finite classification.

| Lean source | Verified content |
|---|---|
| [PrimeJacobianCM](PrimeJacobianCM.lean) | No cubic eigenvalue in the whole rational Frobenius field |
| [PrimeJacobianProjection](PrimeJacobianProjection.lean) | Trace relation, row criterion, and independence for arbitrary CM projections |
| [PrimeJacobianCompression](PrimeJacobianCompression.lean) | Gram identities as hypotheses, section dependence, and kernel obstruction |
| [PrimeJacobianGluing](PrimeJacobianGluing.lean) | Kernel graph on 3-torsion and injectivity with explicit fixed-point hypotheses |
| [PrimeJacobianSharp](PrimeJacobianSharp.lean) and [PrimeJacobianSandwich](PrimeJacobianSandwich.lean) | Dual composition, strict norm gap, lower bound and equality case |
| [PrimeJacobianScalars](PrimeJacobianScalars.lean) and [PrimeJacobianFinite](PrimeJacobianFinite.lean) | Two finite eigenvalues, exact defect, surjectivity and scalar tests |
| [PrimeJacobianRows](PrimeJacobianRows.lean) and [PrimeJacobianClassification](PrimeJacobianClassification.lean) | Exhaustiveness for arbitrary surjective additive projections and arbitrary induced functions |

The standalone project pins Lean and Mathlib to v4.29.1. In the unpacked project directory run

~~~sh
lake exe cache get
lake build
~~~

