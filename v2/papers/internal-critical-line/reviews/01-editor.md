# Handling editor’s report

**29 December 2026 · Round 3**  
Karl J. Kreder III, *A Sharp Critical-Line Theorem for Finite Prime Traces*  
Source reviewed in full, `tmp/pdfs/round3/finite-prime-traces.tex`, SHA-256 `9b6188e5ec665b75fb975f9dff6951b5730cedd97d3b0b428f56ea0be2b9f3d4`.

## Decision

**Decline without external review at a leading general mathematics journal.** I would encourage a substantially shorter submission to a journal in spectral theory or matrix analysis. The main obstacle here is mathematical reach. The paper gives a persuasive quantitative answer for one special family of transfer matrices. Its broader consequences remain to be demonstrated. A clearer title would help readers find the result, but would leave this editorial decision unchanged.

The best result is in §5.4. At a fixed nonreal energy, the excess exponential growth of an arbitrary product is controlled on both sides by a sum of costs depending on the individual coefficients. This is surprising because the order affects the trace and the coefficients may be unbounded. The key step converts a discrepancy in the eigenvector at two adjacent bonds into a cost for a specified coefficient (lines 816–845). The example of one exponentially large exceptional coefficient explains exactly why a count of exceptional sites misses the point. I would make this result the reason to read the paper.

## Assessment against the literature

* **Reality and the midpoint.** Over the complex numbers, [Teschl, §7.2, (7.40)](https://www.mat.univie.ac.at/~gerald/ftp/book-jac/jacop.pdf#page=134) identifies the zero discriminant with a Floquet angle of \(\pi/2\). Here \(L_i=D_i^*D_i\) and \(z=-w^2\). This already explains the real \(w\) and hence the line in the title. The doubled Dirichlet realization, cancellation of the invisible modes in the scalar resolvent, and proof over smaller fields are appealing presentations of this structure. I see limited independent general-journal interest in this part.
* **Sharp growth.** The discussion at lines 1184–1207 is commendably candid. Balancing the weights on the unit bonds gives \(y\le(q-q^{-1})/2\) immediately over \(\mathbb C\). [Molinari, Remark 1](https://arxiv.org/pdf/0808.1241#page=4) supplies a related method in a different model. [Xue et al., supplement, (1), (10)–(11)](https://arxiv.org/pdf/2109.14628#page=7) give the constant-cell contact calculation after substitution. Neither comparison by itself supplies the paper’s two-sided stability estimate. The local square identity, coefficient rigidity and quantitative control for arbitrary lists constitute the strongest case for originality. This targeted comparison leaves questions of priority open.
* **Bands.** A norm-one perturbation gives the closed inclusion, and the constant-word zeros sample a cosine grid. [Han, Theorem 1.5 and its proof](https://arxiv.org/pdf/1704.04603#page=8) give a useful parallel for a different random Jacobi family. The points to highlight here are strict exclusion at a constituent boundary when no other open band covers it, the estimate for nearby complex parameters, and the role of square roots in the dyadic construction.

## Changes in priority order

1. **State the optimization problem precisely.** The opening question suggests a minimum at a prescribed energy. Theorem 1.1 establishes attainment of the trace bound at *some* energy for each \(m\ge2\) over \(\mathbb C\). Even with unrestricted positive lengths, exact trace equality requires a phase condition in addition to the optimal multiplier modulus. For example, \(w=iy\), \(y>0\), makes every matrix strictly positive, so the trace cannot have zero real part. Move the qualification at lines 789–792 into the abstract. With Gaussian primes, if \(\nu=\sqrt{1+|w|^2}\) has distance \(\delta>0\) from the allowed lengths, §5.4 already gives an excess of at least \(\tfrac14\log(1+c\delta^2)\) in the per-step log multiplier. For that alphabet, only energies on the circles \(1+|w|^2=N(p)\) can realize the proposed limiting rate. Say so explicitly.
2. **Retitle and reorder.** I suggest *Sharp growth and stability for periodic Jacobi matrices with alternating couplings*. Start with the alternating \(a_j,1\) system, its determinant-one transfer and its Floquet interpretation. State the stability theorem immediately after the growth bound. Give the short complex argument first to show which question it leaves unanswered. Follow with the local square, equality and stability proofs. Place the midpoint and band results afterwards. Keeping the example at \(-3\) with the midpoint figure would give that section an effective opening.
3. **Separate the dependencies.** The incidence laws and the companion reconstruction theorem occupy the first technical section, although no coefficient estimate uses them. Move that derivation to a companion or appendix, and identify exactly where the placements producing \(d^2\) are chosen. Keep the ordered-field formulation if desired, with the constructible-number and infinitesimal examples that explain its purpose. Compress the formal-verification appendix to its scope statement and an accessible versioned reference. Its present distinction between checked statements and paper proofs is important. I did not audit Lean or the companion manuscript.
4. **Reach a second audience with a consequence.** The minimum growth rate over words is closely related to the [lower spectral radius studied by Bochi and Morris, §1.1](https://arxiv.org/pdf/1309.0319#page=1). The paper could address what actually minimizes the normalized trace when the preferred coefficient is missing. The following example illustrates the difference this makes.

## Optional mathematical suggestion from the editor

This argument is additional to the submitted text. Take consecutive distinct allowed Gaussian prime lengths \(a<b\), put \(\nu^2=ab,\ y=\sqrt{ab-1},\ w=iy\). **At every even length, precisely the cyclically alternating lists of lengths \(a,b\) minimize the normalized trace** among all words of that length. In particular a mixed list beats every constant list. This statement concerns lengths, so primes with identical norms are interchangeable.

Here is a proof. All Gaussian prime norms except 2 are \(1\bmod 4\), and the next after 2 is 5. Thus \(b^2-a^2\ge3\), giving \(ab>a^2+1\). Write \(h=y/\nu\), so \(h^2>a/b\). The normalized matrices \(A_{c^2}(y^2)/c\) are simultaneously similar to

\[
U_c=D_c H,\qquad D_c=\operatorname{diag}(c,ab/c),\qquad
H=\begin{pmatrix}1&h\\h&1\end{pmatrix}.
\]

Conjugate first by \(\operatorname{diag}(1,y)\), then use the basis \((1,0)^\top,(y,1)^\top/\nu\). With remaining product \(W\), the trace is \(c(HW)_{11}+(ab/c)(HW)_{22}\). Since \(HW=HXH\) for an entrywise nonnegative \(X\), either diagonal entry is at least \(h^2\) times the other. Differentiation gives strict decrease for \(c\le a\) and strict increase for \(c\ge b\). Hence only \(a,b\) need be considered.

Expand each \(H=(1-h)I+h\mathbf1\mathbf1^\top\). The rank-one factors cut the cycle into consecutive segments. Apart from a positive coefficient, each summand is the product over segments of

\[
2\nu^k\cosh\!\left((\#b-\#a)\log(b/a)/2\right),
\]

where \(k\) is the segment length. With no cuts take the whole cycle as one segment. An alternating even cycle minimizes every factor simultaneously by parity. Equal neighbors give strict excess in a summand isolating those two sites as a segment. For length two use the whole cycle. This proves the assertion.

This example would give the arithmetic restriction and the order of the factors a concrete role in the central question. A general account of minimizers away from these special energies would be a substantial further step.
