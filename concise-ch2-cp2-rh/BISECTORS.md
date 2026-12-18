# Signed bisectors from the two tables

[The datum theorem](RHBisectorLaws.lean#L93) obtains projection, incidence and bisector laws on the same frame. [The model theorem](RHBisectorLaws.lean#L105) realizes all three and their record without arguments. The results here use the independent branch, before introducing primes or a spectral recurrence.

## What one column tells us

The incidence column of \(A\) records for each probe \(X\) whether \(h(X,A)=0\). On either face [incidence](RHBisectorLaws.lean#L23) depends only on the two columns. On the compact face a single normalized reading tests agreement of the *entire* columns. For any pair admitting a reading,
\[
 q(A,B)=0\quad\Longleftrightarrow\quad
 \bigl[\forall X,\ h(X,A)=0\ \Longleftrightarrow\ h(X,B)=0\bigr].
\]

The [proof](RHCompactColumn.lean#L21) projects \(A\) onto \(B\). If quadrance vanishes, the residual has zero norm and compact anisotropy makes it zero. Conversely the residual is perpendicular to \(B\), so agreement of columns makes it perpendicular to \(A\). Its norm is then zero. The [literal equality](RHCompactColumn.lean#L44) uses the separation of row names supplied by the datum. The inference from zero norm to zero vector requires the compact sign.

## Comparing two foci

For either sign put \(d_X=h(X,X)\) and \(M_A(X)=h(X,A)h(A,X)\). Where the denominator is nonzero, the normalized pair modulus is \(\eta_A(X)=M_A(X)/(d_Xd_A)\) and \(q=1-\eta\). The [incidence determinant](RHBisector.lean#L73) is \(d_Xd_Aq=d_Xd_A-M_A(X)\), and zero modulus means incidence.

The [polynomial](RHBisector.lean#L28) is defined from the pairings before division,
\[
 B_{A,B}(X)= M_A(X)d_B-M_B(X)d_A.
\]
It has [one value on rows](RHBisector.lean#L62) even when a diagonal vanishes. The [signed difference](RHBisector.lean#L89) satisfies
\[
 B_{A,B}(X)=d_Xd_Ad_B\bigl(\eta_A(X)-\eta_B(X)\bigr)
\]
where both readings exist. Hence the bisector is precisely [equality of the moduli](RHBisector.lean#L121) on that domain. At a null probe the polynomial can still be evaluated and a normalized modulus is unavailable. For example, on the negative face take \(X=(1,i,0)\), \(A=(1,0,0)\), \(B=(0,1,0)\). Then \(d_X=0\) and the polynomial is \(-2\).

[Independent changes of representative](RHBisectorScale.lean#L46) give
\[
 B_{\lambda A,\mu B}(\nu X)
 =|\lambda|^2|\mu|^2|\nu|^2 B_{A,B}(X).
\]
The [zero locus](RHBisectorScale.lean#L89) therefore descends to the three incidence columns, including signed null columns. This proof applies the scaling law in both directions using the recovered [column criterion](RHPolarRows.lean#L85).

[Preservation of the pairing](RHBisectorLaws.lean#L39) transports the value at related points. For a total relation [the image theorem](RHBisectorLaws.lean#L50) derives a preimage on rows for every aligned target on each level. There is no separate surjectivity premise.

## Two real representatives

For points with self-adjoint coordinates \((a,b,0)\), \((c,d,0)\) in the compact plane write \(D=(a^2+b^2)(c^2+d^2)\). The [minor theorem](RHRealMinor.lean#L34) gives \(Dq=(ad-bc)^2\) when the quadrance exists. Exchanging \(c,d\) leaves \(D\) unchanged. The [product theorem](RHRealMinor.lean#L68) computes the signed product before squaring,
\[
 (ad-bc)(ac-bd)=(a^2+b^2)cd-ab(c^2+d^2).
\]
Both identities use the recovered determinant operations. The points may be proportional. The step to normalized quadrance requires \(D\ne0\).

The [register](verification/native/applications.tsv) separates the frame proofs from the domain conditions at particular points. A theorem comparing all motions preserving a pairing retains the preservation law as the condition on each such motion.
