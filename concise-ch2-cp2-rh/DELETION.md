# What exact return would say at one prime

The [two-prime test](TWO-FIVE.md#one-comparison-of-two-paired-defects) uses one paired coefficient at each of \(2\) and \(5\). Its measurement is the sum of squared norms obtained by applying the following operation to each side of the paired product separately. There is a second way to organize the same data. Keep the two factors separate at either prime. The change in one leading coefficient then determines a scalar motion of the whole plane. **An unchanged diagonal at the reference point is necessary and sufficient for that motion to preserve both tables.** This is an equivalence. To apply it to RH we would need an independent reason for the diagonal to be unchanged at zeta zeros.

The [joint construction at 2, 5 and 10](TEN.md#read-the-three-multipliers-from-the-deletions) uses both surviving coefficients and identifies the motion for the common multiples.

## Before pairing the factors

Work first in ordinary complex analysis. Suppose \(\rho=x+it\) is a zero of \(\zeta\) of order \(m\) in the open strip. For \(n=2\) or \(5\), remove terms divisible by \(n\) from the [Dirichlet series](https://dlmf.nist.gov/25.2.E1) in its half-plane of convergence and continue the identity
\[
 \zeta_{(n)}(s)=(1-n^{-s})\zeta(s).
\]
Write \(a,b\) for the coefficients of \((s-\rho)^m\) before and after deletion. The multiplier is nonzero in the strip. Hence
\[
 a\ne 0,\qquad b=(1-n^{-\rho})a,\qquad a-b=n^{-\rho}a.
\]
This calculation uses the first nonzero coefficient even when \(m>1\).

Choose \(p=1+i\) for \(2\) and \(p=2+i\) for \(5\), so \(N(p)=p\bar p=n\). Compare the reference \(a\) with the scaled difference \(T=p(a-b)\). The multiplier of the motion and the squared norm ratio are
\[
 M=\frac{T}{a}=p\,n^{-\rho},\qquad
 \boxed{\frac{N(T)}{N(a)}=N(M)=n^{1-2x}.}
\]
At either prime the ratio is one exactly when \(x=1/2\). The ratio concerns the scalar norm. No division of cubic table labels is involved. Different prime associates give different phases and the same norm. Deleting the rational prime \(5\) introduces one factor even though there are two conjugate Gaussian primes over it.

For comparison, the earlier Mathlib development in
`papers/riemann-hypothesis/spectral-compatibility-proof-v2/ArithmeticKernelReturn.lean`
computes this same residual for a reciprocal Gram diagonal in
`arithmetic_gram_return_eq_residual`. The current proof does not import that development.

## What a diagonal detects in Lean

On the recovered scalar axis, supply \(p,a,b\) with \(a\ne0\). The [action](RHDeletion.lean#L22) is specified by the equations \(b+d=a,\ pd=T,\ Ma=T\) and \(y=Mx\). All operations are graphs from the geometry. The [existence and uniqueness proof](RHDeletion.lean#L39) supplies \(M\) and a total action without a symmetry premise.

The [return theorem](RHDeletion.lean#L58) proves that each of the following tests is equivalent to every other one.

* The compact table gives the same label at \((a,a)\) and \((T,T)\).
* The partner table gives the same label at those two positions.
* \(N(M)=1\).
* Multiplication by \(M\) preserves every label of both tables and commutes with every symmetry of each table.

In fact, if **any** symmetry of either table sends \(a\) to \(T\), [there is a unique central extension](RHDeletionExtension.lean#L21) of this input and output. Uniqueness is among central symmetries. Other symmetries need only agree at the measured point. [Rescaling](RHDeletionChange.lean#L20) both \(a,b\) by a common nonzero scalar leaves the whole graph unchanged.

## After pairing the factors

Let \(c,h\) denote the corresponding coefficients of \(\zeta(1-s)\) and \(\zeta_{(n)}(1-s)\) at \(\rho\). The [functional equation](https://dlmf.nist.gov/25.4.E2) gives the same order \(m\). Set
\[
 u=n^\rho,\quad v=n^{1-\rho},\quad X=ac,\quad Y=bh,\quad
 z=u+v-(n+1),\quad \ell=v-u .
\]
The [paired calculation](RHDeletionPair.lean#L33) uses \(uv=n,\ u(a-b)=a,\ v(c-h)=c\) to derive
\[
 nY+zX=0.
\]
Consequently the real reading of \(Y/X\) tests \(z=z^*\). This permits both a conjugate pair and two individually real roots. The [second test](RHDeletionSkew.lean#L21) eliminates the extra possibility,
\[
 z=z^*\ \text{and}\ \ell^*=-\ell
 \quad\Longleftrightarrow\quad u^*=v
 \quad\Longleftrightarrow\quad N(M)=1 .
\]
The last equivalence follows from \(Mu=p\) and \(N(p)=uv\) in the [norm proof](RHDeletionNorm.lean#L55).

Both tests can be expressed by comparisons in the original tables. For \((Y,X)\) and \((\ell,i)\), [compare the inputs in opposite orders](RHTranspose.lean#L21) and repeat with the first input doubled to resolve the cubic ambiguity. The latter comparison tests whether \(\ell/i\) is real. Equivalently, [compare the distances](RHMirrorDistance.lean#L86) from the first input to the two opposite quarter-turns of the second. Swapping the turns has no effect. The [proof from the datum](RHMirrorLaws.lean#L63) also supplies examples that pass and fail at every nonzero reference.

## Reading the difference from the next coefficient

Here we use ordinary Taylor series again. In the notation of [the paired test](TWO-FIVE.md), put \(w=s-\rho\). Write
\[
 G_1(s)=w^{2m}(X+X_1w+\cdots),\qquad
 G_n(s)=w^{2m}(Y+Y_1w+\cdots).
\]
After cancelling \(w^{2m}\), the continued quotient is \(R(s)=(1-n^{-s})(1-n^{s-1})\). Thus
\[
 R(\rho)=\frac YX,\qquad
 R'(\rho)=\frac{Y_1X-YX_1}{X^2}
         =\frac{\log n}{n}(v-u).
\]
The first observation asks whether \(R(\rho)\) is real. The second asks whether \(R'(\rho)\) is purely imaginary. They measure complementary components. For \(D=n^{x-1/2}-n^{1/2-x}\) and \(\theta=t\log n\),
\[
 \sqrt n\,\Im R(\rho)=-D\sin\theta,\qquad
 \frac{\sqrt n}{\log n}\Re R'(\rho)=-D\cos\theta .
\]
Squaring and adding leaves \(D^2\). One can therefore use two leading paired readings at \(2,5\), a leading and a next paired reading at one prime, or a single norm comparison before pairing. The two-prime version uses only leading coefficients and excludes a common nonzero resonant height by multiplicative independence.

## Scope

The [joint laws](RHDeletionLaws.lean#L60) construct the local deletion data for arbitrary nonzero internal \(u,a,c,p\) with \(N(p)=n\). They are part of [the result from the datum](RHReturn.lean#L127). No analytic function or logarithm is an input to this Lean result. The ordinary complex powers, Taylor expansions and identification with the recovered axis are outside the formalization.

The missing implication is that a nontrivial zeta zero supplies a label-preserving motion sending \(a\) to \(p(a-b)\), or equivalently that the indicated diagonal agrees. The coefficient equations themselves hold away from zeros as well, with order zero. The [changed factor at 3](TWO-FIVE.md#which-part-needs-a-global-argument) also preserves both local deletion identities while introducing an off-line zero. Any proof of return must use more information about the actual zeta function.
