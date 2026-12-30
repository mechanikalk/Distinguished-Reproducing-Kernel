# Two prime readings and the composite at 10

The [two product tests](TWO-FIVE.md#two-product-tests-at-norm-10) pair the two local splits in both orders. They factor the signed energy gap. The deletion at 10 below uses the common multiples of 2 and 5, which fixes the corresponding composite action.

Let \(N(z)=zz^*\) be the squared norm and let \(M\) be a nonzero multiplier on the recovered axis. The geometry measures it in the two inverse directions by
\[
 R(M)=N(M)+N(M^{-1}).
\]
This is the normalized quantity \(E_n=H_n/|X|^2\) of the [two-defect calculation](TWO-FIVE.md#one-comparison-of-two-paired-defects) when \(M=p/n^\rho\) and \(N(p)=n\).

**The finite theorem.** Let \(M_2,M_5\) be any nonzero multipliers, and put \(M_{10}=M_2M_5\). Compare their three readings at the same unit column of the compact table. Then
\[
 \boxed{
 K(R(M_2),1)=K(R(M_5),1)=K(R(M_{10}),1)
 \quad\Longleftrightarrow\quad
 N(M_2)=N(M_5)=1.}
\]
The right side means that both multiplications preserve every entry of both tables and commute with every symmetry of each table. The [formal result](RHReadLaws.lean#L120) constructs these multipliers from coefficient data. It tests the common label as a conclusion. The construction of the composite requires no third prime, logarithm, ordering of the roots, or assumption that the multipliers come from a common exponent.

## What the two comparisons tell us separately

Write \(a=N(M_2), c=N(M_5)\). In particular \(a,c\) are positive. Write \(F(a)=a+1/a\), so \(R(M_2)=F(a)\). Put
\[
 S=F(a),\qquad T=F(c),\qquad U=F(ac),\qquad V=F(a/c).
\]
The four measured values satisfy \(ST=U+V\) by distributivity. The [two ways of comparing them](RHReadProducts.lean#L55) have different consequences.

| Observation | Exact consequence in both directions |
|---|---|
| \(S=T\) | \(ac=1\) or \(a/c=1\). At least one composite returns. |
| \(U=V\) | \(a=1\) or \(c=1\). At least one individual multiplier returns. |
| \(S=T=U\) | \(a=c=1\). Both individual multipliers return. |

The first row follows because the unordered pairs \(\{a,a^{-1}\}\) and \(\{c,c^{-1}\}\) have the same sum and product. For the second row, apply the same argument to the two composites. Equality means \(ac=a/c\) or \(ac=c/a\). The only positive self-inverse is 1. The two pairings have different meanings. Multiplying in the opposite order leaves \(U\) unchanged. Inverting just the second multiplier gives \(V\).

### Where the cubic enters

Suppose \(S=T=U\). The first comparison gives \(a=c\) or \(a=c^{-1}\).

* If \(a=c^{-1}\), then \(U=2\). Thus \(a+a^{-1}=2\), so \(a=c=1\).
* If \(a=c\), then \(F(a)=F(a^2)\). The two possible matches give \(a=a^2\) or \(a=a^{-2}\). The first gives \(a=1\) since \(a\ne0\). The second gives **\(a^3=1\)**.

The [Lean argument](RHReadProducts.lean#L83) resolves the last case using the previously established injectivity of the cube on self-adjoint scalars. The same cubic result makes [comparison with the fixed unit](RHReadPair.lean#L85) injective on the real readings. The converse follows by substituting \(a=c=1\). The cubic follows here from the two ways reciprocal roots can match. This is a deduction about an already constructed geometry.

## Why the third comparison matters

Take \(M_2=1+i,\ M_5=(1+i)^{-1}\). The first two readings are both \(5/2\). Their product multiplier is 1, so its reading is 2. This gives \(S=T\) and an exact return at the product, while neither factor returns. In particular **return of the product** and **agreement with the product reading** have different logical force. The [internal example](RHReadLaws.lean#L53) works on every recovered frame. The same proof constructs a quarter-turn whose reading agrees with those of its square and the unit.

Even strict bounds on each local root leave the ambiguity. In ordinary Gaussian rationals take
\[
 (u_2,v_2)=(3/2,4/3),\qquad
 (u_5,v_5)=((9-3i)/4,2+2i/3).
\]
Each pair has product \(n\) and both absolute values lie strictly between 1 and \(n\). With \(p_2=1+i,\ p_5=2+i\), both multipliers \(p_n/u_n\) are \(2(1+i)/3\). Consequently
\[
 S-2=T-2=\tfrac1{72},\qquad U-2=\tfrac{289}{5184}.
\]
These are freely chosen splits. They cannot come from one complex exponent. The [finite tests](test_continuants.py) check both examples, all four combinations of the first two comparisons and the identities on a grid of Gaussian rational norms.

## Read the three multipliers from the deletions

Supply the first nonzero coefficient \(A\) of the original series and the corresponding coefficients \(B,C\) after deleting the multiples of 2 and 5 separately. The [input conditions](RHReadLaws.lean#L96) on the recovered axis are \(A\ne0,\ B\ne A,\ C\ne A\). Either \(B\) or \(C\) can vanish. The coefficients recover \(u_2,u_5\) by
\[
 u_2(A-B)=A,\qquad u_5(A-C)=A.
\]
The [two orders of deletion](RHCompositeDelete.lean#L32) give one double deletion \(D\) and one common contribution \(j\). They satisfy
\[
 AD=BC,\qquad j=A-B-C+D,\qquad (u_2u_5)j=A.
\]
The product identity has a [separate proof](RHCompositeDelete.lean#L95). It is not supplied to the construction. The multipliers satisfy
\[
 M_2 A=p_2(A-B),\qquad M_5 A=p_5(A-C),\qquad
 M_{10} A=p_2p_5j.
\]
In particular the third multiplier acts by \(M_2M_5\) on the whole plane. [The root calculation](RHReadRoots.lean#L21) identifies each reading with the normalized sum of squared root norms. For \(M u=p,\ uv=n=N(p)\), it proves \(n R(M)=N(u)+N(v)\). The [discriminant and distance theorem](RHDeletionSkew.lean#L81) identifies the excess \(n(R(M)-2)\) with the squared distance from \(v\) to \(u^*\).

There are two distinct uses of 10. In ordinary complex analysis, start with the [Dirichlet series](https://dlmf.nist.gov/25.2.E1) where it converges. Filtering the terms and continuing the finite identities gives the following multipliers of \(\zeta(s)\).

| Terms retained | Multiplier | Leading coefficient at the zero |
|---|---|---|
| Coprime to 10 | \((1-2^{-s})(1-5^{-s})\) | \(D\) |
| Multiples of 10 | \(10^{-s}\) | \(j\) |
| All except multiples of 10 | \(1-10^{-s}\) | \(A-j\) |

Thus \(j=10^{-\rho}A\), even at a multiple zero. The coefficient \(D\) alone cannot be used as the third deletion in the formula for \(M_{10}\).

### A calculation with the actual coefficients

[The numerical check](check_coefficients.py) samples the paired function on small circles. On one side only, it deletes 2, 5 and both primes, separately sampling the multiples of 10. It compares the two calculations of \(j\), the two calculations of the product multiplier, and the reciprocal readings against the paired discriminant formula. The [base example and the modification at 3](TWO-FIVE.md#numerical-illustration) give the following values, rounded to six decimal places.

| Input near the specified point | \(S\) | \(T\) | \(U\) | \(V\) |
|---|---:|---:|---:|---:|
| Zeta at \(0.5+14.134725142i\) | 2.000000 | 2.000000 | 2.000000 | 2.000000 |
| Modified function at \(0.630929754+5.719201735i\) | 2.033035 | 2.180262 | 2.374702 | 2.057848 |

The modified function still satisfies all the deletion and multiplication identities. The comparison of common labels fails there. These double precision checks have no certified error bounds.

## Reading the same test directly from contacts

The [contact criterion](CONTACT.md#one-pair-of-points-three-images) replaces the three label comparisons with one pair of points whose three images are incident. It also distinguishes transport paired with a reflected zero from simultaneous return by the original coefficient.

## Boundary of the result

For the usual complex specialization \(u_n=n^\rho\), the readings become \(n^{2\Re\rho-1}+n^{1-2\Re\rho}\). In that setting equality already at 2 and 5 forces the critical line by [strict growth away from the line](TWO-FIVE.md#one-comparison-of-two-paired-defects). Including 10 gives a purely algebraic test that also works for independently chosen multipliers in Lean. Neither comparison is supplied by the fact that the two deletion orders agree.

The missing implication is that actual zeta coefficients at every nontrivial zero produce the common label. The local algebra also applies at ordinary nonzero values if one uses coefficients of order zero. A [change of the prime 3](TWO-FIVE.md#which-part-needs-a-global-argument) even introduces off-line zeros without changing these deletion identities. This is why the reduction still needs a fact specific to the actual zeta zeros.

The [result from the datum](RHReturn.lean#L127) and the [constructed model](RHReturn.lean#L136) contain the finite theorem for either orientation. Complex powers, analytic continuation, and a representation of the analytic coefficients on the recovered axis remain outside the Lean proof.
