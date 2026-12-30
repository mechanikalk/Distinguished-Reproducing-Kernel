# Referee report on *A Sharp Critical-Line Theorem for Finite Prime Traces*

**Recommendation — Major revision for a specialist journal in spectral theory or matrix analysis.** I find the main spectral claims correct under their stated hypotheses. The two-sided stability estimate in §5.4 is the strongest reason to publish. The title and order of presentation give it too little prominence. The reality of the spectral parameter, the Floquet interpretation and the complex growth bound each have short explanations in familiar operator theory. A specialist reader needs to see early what the stability result adds to those explanations.

I reviewed the entire round 3 TeX source. Line references below are to that version. I checked the spectral arguments independently and sampled the cited literature. I did not audit the companion incidence reconstruction, run Lean or establish priority through an exhaustive literature search.

## Findings and requested revisions

1. **Lead with the extremal problem and the stability theorem** (lines 57–97, 128–184, 218–243, 1184–1233). I would suggest *Sharp Growth and Stability for Alternating Jacobi Transfer Matrices*, with Gaussian prime norms as a featured application. Put the first-order operator and its alternating couplings near the beginning. State the stability theorem there, including the lower cutoff on lengths and the fixed nonreal energy. The significant conclusion is a coefficient criterion for asymptotic equality at one energy, independent of the period and upper size of the coefficients. Give the sparse exponential exception in the introduction. A diagonal gauge and the imaginary part of the operator already give the basic complex bound, as §7.2 correctly explains. [Molinari, Remark 1](https://arxiv.org/pdf/0808.1241#page=4) is an apt comparison for that argument. The one-cell contact formula also agrees with [Xue et al., supplemental equations (1), (10) and (11)](https://arxiv.org/pdf/2109.14628#page=7). Neither comparison establishes the two-sided coefficient estimate. I would retain the measured wording on priority.

2. **Clarify the quantifiers in “sharp”** (lines 67–70, 158–166, 776–792). The paper proves attainment for each \(m\ge2\) at some energy over \(\mathbb C\), using the prime \(2+i\). Put “at a suitable nonreal energy for each \(m\)” in the abstract. At a prescribed height \(y\), the distinction between positive real lengths and prime lengths matters. For arbitrary positive lengths choose
   \[
   \theta=\frac{\pi}{2m},\qquad a=\sqrt{1+y^2}\sec\theta,\qquad
   x=-\sqrt{1+y^2}\tan\theta .
   \]
   Then \(\eta=e^{i\theta}\) in the paper's proof, so equality holds for every \(y>0\) and \(m\ge2\). For \(m=1\), equality would require \(\operatorname{Re}\eta=0\), which is impossible. The distinct one-step equality in the uniform estimate is correct. The two estimates use different denominators.

3. **Give the spectral comparison before the geometric motivation** (lines 245–437, 439–466, 1116–1182). In the second-order Jacobi equation the energy is \(-z=w^2\), the diagonal at \(j\) is \(1+a_{j+1}^2\), and the coupling from \(j\) to \(j+1\) is \(-a_{j+1}\). Writing this explicitly fixes the sign and period conventions in [Teschl, §7.2, equation (7.40)](https://www.mat.univie.ac.at/~gerald/ftp/book-jac/jacop.pdf#page=134). The first-order operator instead has energy \(w\). The unit multiplier \(i\) selects the zeros of the half-trace. This explains why the critical line appears under the chosen change of coordinates. Keep the disclaimer concerning zeta. Condense the incidence discussion or move it to an appendix. The laws supply a scalar setting via a companion theorem. The placement of \(d,\bar d\), the graph of \(D\) and the doubled path are additional choices of the model. Also change “propagate a stationary trial with any initial pair” at lines 456–457 to “propagate a solution of the interior equations with any initial pair.” The exterior conditions still have to be imposed.

4. **Retain the doubled-path argument** (lines 474–600, 1129–1182). The factor \(v\) is essential. At \(v=0\) the first Dirichlet problem forces \(z<0\), and simultaneous vanishing of the trace contradicts \(\det M>0\). The continuant and the deleted midpoint minor give \(v\tau\) and \(v^2\) respectively, including the empty minor at \(m=1\). I checked the derivative normalization \(v(r)\tau'(r)=\Delta\|X(r)\|^2\) and the residue \(v(r)/\tau'(r)\). The finite cyclic subspace argument and the two equal signed weights follow. In the complex specialization, the usual \(i\)-twisted problem alone already gives reality. The midpoint viewpoint earns its place by explaining which eigenvalues disappear from the observed spectral measure.

5. **The growth, equality and stability proofs pass** (lines 602–898). The two boundary experiments give exactly \(W+zU\). For nonzero \(v\), strictness of \(U>N(v)\) at \(m>1\) suffices off the line. For the length bound, the positive current excludes \(\rho=1\). Completing the square then forces all \(\delta_j=0\) at minimal multiplier growth, including \(\delta_0\) by the boundary condition. The reverse triangle inequality adds the independent phase condition for trace equality. In the lower stability proof the boundary term in the estimate for cell 1 is valid because \(N(\delta_m)/G_m=N(\delta_0)/G_0\). In the upper proof the singular-value calculation is correct and the cutoff \(a_j\ge1\) enters when bounding \(1+\nu/a_j\). The compact-uniform statement follows since \(B\) stays away from one. No claim of optimality of the stability constants is justified or needed.

6. **The open-band and moving-parameter statements pass** (lines 900–1114). The second current is decisive when \(\ell=1\). Every cell would have to be in the difference direction, making the multiplier real, whereas a trace zero requires \(\pm i\). This correctly allows an endpoint of one band lying in the interior of another. The escape estimate is uniform in the word after normalization. Local finiteness of Gaussian lengths is what makes the union closed in the Archimedean field. For arbitrary length sets, a closure on the union would generally be necessary. The dyadic construction handles double roots and needs no completeness. The infinitesimal counterexample is sound because a single infinitesimal is smaller than **every** positive ordinary rational, even when the rational lower bound depends on the word. At lines 1025–1026 say explicitly that a single pair \((P,w')\) must meet both tests for each tolerance. The definition has the right quantifiers.

7. **Keep the verification boundary** (lines 1248–1333). The appendix correctly distinguishes the mathematical proofs of growth, equality, stability and general band closure from the reported formal results. A public, versioned location for the companion manuscript and the referenced source snapshots would make the provenance easier to check.

## Suggested strengthening for all positive lengths

The following is a proposed improvement to §5.4. It also identifies precisely why the printed rate criterion cannot simply lose its cutoff. Let
\[
D_a=(a-\nu^2/a)^2,\qquad c=\frac{y^2}{B^2(1+y^2)}.
\]
For every \(a_j>0\), one can obtain
\[
\prod_j(1+cD_{a_j})
\ \le\ \left(\frac{\rho}{B^m}\right)^2
\ \le\ \prod_j\left(1+\frac{D_{a_j}}{B^2-B^{-2}}\right).
\]
The upper bound follows directly from the paper's singular-value identity. For the lower bound assume \(\operatorname{Im}w=y>0\) and use the bond column \(b_j=(u_{j+1},v_j)^{\mathsf T}\). Define
\[
H=\tfrac12\begin{pmatrix}y&i\\-i&-y\end{pmatrix},
\qquad h_j=b_j^*H b_j=J_j+\tfrac y2\big(N(u_{j+1})-N(v_j)\big).
\]
The current identity gives
\[
h_j-B^2 h_{j-1}=\tfrac y2\big(N(\delta_j)+N(\delta_{j-1})\big).
\]
This holds on every input column. With \(T=T(a)\) as in the paper and \(M=T^*HT\), it says \(M-B^2H\) is positive semidefinite. The matrix taking \(b_{j-1}\) to \((\delta_j,\delta_{j-1})^{\mathsf T}\) has determinant \(-iB(a-\nu^2/a)\). Thus \(\det(M-B^2H)=y^2B^2D_a/4\). Since \(\det M=\det H=-(1+y^2)/4\), we obtain
\[
4\det(M-qH)=-(1+y^2)(q-B^2)(q-B^{-2})+q y^2 D_a.
\]
At \(q=B^2(1+cD_a)\) the right side is \(y^2D_a/B^2\). For \(D_a>0\) the second diagonal entry stays positive as \(q\) increases from \(B^2\), because \(H_{22}<0\). Hence \(M-qH\) is positive definite. For \(D_a=0\) the initial semidefinite inequality suffices.

If any \(D_{a_j}>0\), the first identity gives \(h_m>B^{2m}h_0\). Since \(h_m=\rho^2h_0\) and the paper has already proved \(\rho\ge B^m\), it follows that \(h_0>0\). Iterating \(h_j\ge q_j h_{j-1}\) proves the lower product bound. If all \(D_{a_j}=0\), the constant-coefficient calculation gives equality. This proof works over the stated ordered fields.

The resulting rate criterion uses the mean of \(\log(1+D_{a_j})\). For \(a_j\ge1\) it is equivalent to the printed criterion since \(D_a=(a-\nu)^2(1+\nu/a)^2\). With \(m-1\) lengths \(\nu\) and one \(e^{-m}\), the printed unweighted mean tends to zero but the normalized logarithmic trace rate tends to \(\log B+1\) by the two product bounds. This example is outside the printed theorem.

## A possible arithmetic consequence

At a fixed \(y>0\) take the infimum of \(|\tau|/R\) over all Gaussian words of fixed length \(m\) and all real \(x\) with \(w=x+iy\). For odd \(m\) the lower bound is the infimum. Repeat a prime of length \(a\to\infty\) and take \(x=\sqrt{a^2-1-y^2}\). Then \(\eta\to-i\), and the limiting multiplier is purely imaginary.

For even \(m\) there is a strict gap unless equality is actually attained. Indeed, a sequence approaching the lower bound would have \(\rho\to B^m\). The **printed** lower stability estimate, with \(c\) depending only on \(y\), forces \(a_j-\nu\to0\) in every cell. Bounded \(\nu\) along a subsequence gives attainment by discreteness and compactness. If \(\nu\to\infty\), then \(T(a_j)-T(\nu)\to0\) entrywise and the matrices stay bounded, as seen from the formula for \(T\). For fixed \(m\) the trace therefore approaches that of the constant-\(\nu\) product up to an error tending to zero. Its modulus tends to \(B^m+B^{-m}\), since \(\eta\) tends to one of \(\pm i\) along a subsequence and \(m\) is even. This is a contradiction. Such a result would give the prime specialization more substance and answer a question raised by the opening sentence.

## Independent checks

I tested 800 numerical transfer products at 75 decimal digits with periods 1 through 25, including very small and large coefficients, constant optimal lists and single small exceptions. I checked both versions of the stability estimate on their respective domains. I checked strict open-band inclusion for all 5,460 words of lengths 1 through 6 on \(\{\sqrt2,\sqrt5,3,7\}\) via the eigenvalues of \(D_i^*D_i\). I also expanded the proposed Hermitian form identity and determinant polynomial symbolically. No test contradicted the proofs. The numerical checks are supplementary.
