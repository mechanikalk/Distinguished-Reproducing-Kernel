# A Sharp Critical-Line Theorem for Finite Prime Traces

**Proposed outline for approval · Karl J. Kreder III**

**Central question.** If the prime factors, their order and their number can all vary, how small can a trace become away from the line \(s+s^*=1\)? On the line itself, which points can the zeros approach?

**Proposed contribution.** Derive a trace from a specified comparison of the two Hermitian tables. Show exactly which stationary states it detects. Prove a sharp estimate uniform over all nonempty finite prime lists. Locate the first attainable limit of trace zeros and explain why no finite list attains it. This gives the paper a testable claim beyond the location of the zeros of one polynomial.

The intended audience is researchers in spectral theory, incidence geometry and arithmetic. The main text will use ordinary mathematical proofs. The scalar formulation will stand on its own. The incidence formulation will cite the precise reconstruction theorem in [Hermitian Geometry from Incidence](../compact-dual-and-riemann/compact-dual-selection.tex) and spell out how its conclusions enter. Lean references belong in the appendix.

## Proposed main results

Use \(N(u)=uu^*\), \(d=2s-1\) and \(z=d^2\). For a nonempty **ordered** list \(P=(p_1,\ldots,p_m)\) of Gaussian primes in the recovered arithmetic, set \(n_j=N(p_j)\) and \(\Delta_P=\prod_j n_j\). For reference, the transfer and trace to be derived are

\[
 A_n(z)=\begin{pmatrix} n+z&1\\ z&1\end{pmatrix},
 \qquad
 M_P(z)=A_{n_m}(z)\cdots A_{n_1}(z),
 \qquad \tau_P(z)=\operatorname{tr}M_P(z).
\]

**A. The exact zero test.** The trace vanishes if and only if two consecutive copies of the same list admit a stationary trial with zero outer values and a nonzero value at the join. Every such zero satisfies \(s+s^*=1\). The line implication precedes the transfer calculation and works even for unequal lists. The trace equivalence uses repetition.

**B. Sharp separation, the proposed headline theorem.** Uniformly in \(P\),

\[
 \frac{N(\tau_P(d^2))}{1+\Delta_P}
 \ \geq\ (d+d^*)^2.
\]

In complex coordinates the right side is \(16(\operatorname{Re}s-\tfrac12)^2\). A single prime gives equality away from the line. The denominator comes from the endpoint norm. The proof should lead with the identity that explains the estimate. For \(v=(M_P)_{12}\) the forward and backward readings give weights \(W,M\) on the same path with

\[
 N(\tau_P)N(v)=(W-MN(d))^2+WM(d+d^*)^2,\qquad
 W\ge 1+\Delta_P,\quad M\ge N(v).
\]

The case \(v=0\) needs its own argument. This keeps the reason for the critical line visible even at a point where division would lose the proof.

**C. The first spectral bands.** Put \(r=N(d)\), \(\gamma=(\sqrt2-1)^2\) and \(H=(\sqrt5+1)^2\). Every finite trace zero has \(r>\gamma\). In the constructed realization, for \(r\le H\), the following conditions are equivalent.

1. Every neighborhood of \(s\) contains an exact finite trace zero.
2. For every \(\varepsilon>0\) there are \(s'\) and a nonempty list \(P\) with \(N(s'-s)<\varepsilon\) and \(N(\tau_P((2s'-1)^2))/(1+\Delta_P)<\varepsilon\).
3. \(s+s^*=1\) and \(r\ge\gamma\).

State separately what holds in every recovered field. The finite estimates and dyadic approximations are general. Passing to every positive tolerance uses a counting property proved for the constructed realization. No global coverage claim beyond \(H\) is proposed.

## Reading order and page budget

| Section | Pages | Mathematical purpose |
|---|---:|---|
| 1. Which zeros can a finite comparison detect? | 2 | Open with \(p=1+i\). One step has trace \(z+3\). Two steps have trace \((z+3)^2-4\). At \(z=-3\) the doubled two-step problem has a nonzero stationary state that vanishes at the join. Motivate the distinction between an eigenvalue and a detected zero. Announce the uniform estimate and its sharpness. |
| 2. From incidence to adjoint transport | 2–3 | State the positive entry and two return laws. Decode the Hermitian pairing from the two faces of the cubic at \(x\) and \(2x\). Explain the unit and how a cover of principal ideals gives a Gaussian prime step. Equality of all column readings forces \(u=p^*x\). Specify the crossed comparison and account for the common parameter. Identify exactly which choices affect the answer. |
| 3. The line before the recurrence | 2 | Test a nonzero null observation against itself to obtain \(A+d^2M=0\), \(A\ge0\), \(M>0\). Explain the placement of \(d,d^*\) that yields \(d^2\). For paths, zero boundary values make the energy strictly positive on nonzero trials. |
| 4. The doubled path and the visible modes | 3–4 | Derive the transfer from matching boundary terms. Prove both directions of A, including the possibility of a zero midpoint. With \(v=(M_P)_{12}\) and \(L=D^*D\) on the doubled path, derive \(\det(L+zI)=v\tau_P\) and the midpoint resolvent \(v/\tau_P\). Return to the opening example. |
| 5. A sharp estimate for all prime lists | 3–4 | Combine forward and backward column identities on the same list to obtain \(\tau_P v^*=W+zM\), with \(W\ge1+\Delta_P\) and \(M\ge N(v)\). Complete the square. Treat \(v=0\) before division. Prove B and exhibit equality at \(p=1+i\), \(d=\sqrt3\). |
| 6. The first missing point and its approximation | 3–4 | Derive the strict inner exclusion and the non-strict limit bound. Construct exact roots at dyadic powers. Use the overlapping norm-two and norm-five bands to prove C. Close with \(s_0=(1+i(\sqrt2-1))/2\), approached by exact roots yet missed by every finite list. |
| 7. Comparison with periodic Jacobi theory | 2 | Identify the single-period boundary multiplier \(i\) in the complex realization. Explain which conclusions follow from Floquet theory and what the two-copy observation measures. Include simplicity and the equal weights \(v(r_0)/(2\tau'_P(r_0))\) of the two signs at a root \(r_0\) only if they clarify the observation. |
| Appendix. Scope of formal verification | 2 | Map each assertion to its precise formal statement. Separate general results, closed examples, and deductions proved in the manuscript. Record the audit procedure and dependencies. |

Target length is about 22 pages plus references. Use one figure for the doubled path and one for the two overlapping bands, with finite roots distinguished from limiting endpoints.

## Editorial and mathematical checks

- **Priority.** Compare the normalized transfer with [Teschl, §7.2, equation (7.40)](https://www.mat.univie.ac.at/~gerald/ftp/book-jac/jacop.pdf#page=134). At phase \(\pi/2\) the Floquet discriminant vanishes. Check the exact estimate in B against existing discriminant and gap estimates, beginning with [Korotyaev and Krasovsky](https://arxiv.org/abs/math/0205319). Establish which part exceeds known results before making a novelty claim.
- **Dependence on primality.** Identify the arguments valid for general nonzero labels, those using a lower bound on their norms, and those using the actual primes \(1+i\) and \(2+i\). Compare fixed orders even when their products agree.
- **Scope.** The comparison specifies which entries to test. The proof derives the update from these tests. It makes no claim that every conceivable observation has the same zeros. The classical zeta correspondence is outside this paper. Omit the older draft's Euler deletion, analytic continuation and radial-response arguments.
- **Review sequence after approval.** First check each section for quantifiers, exceptional cases, citations and agreement with the formal results. Then revise each section for motivation, notation and readability. Read the revised paper as a whole before independent fresh-context reviews by a journal editor, a specialist in periodic Jacobi operators and a referee checking the mathematics against Lean. Resolve findings, request another check of substantive revisions, and inspect the final arXiv source and PDF.

## Working proof map for the appendix

| Result | Primary sources |
|---|---|
| Datum and column transport | [Selection](../../../concise-ch2-cp2-rh/polarization/RHPolarSelection.lean#L46) · [Column tests](../../../concise-ch2-cp2-rh/incidence-line/RHIncidenceColumns.lean#L26) |
| A and the closed witness | [Line theorem](../../../concise-ch2-cp2-rh/incidence-line/RHIncidenceLine.lean#L61) · [Fixed list](../../../concise-ch2-cp2-rh/incidence-line/RHWeakDouble.lean#L81) · [Trace equivalence](../../../concise-ch2-cp2-rh/incidence-line/RHIncidenceReturn.lean#L67) · [Trace conventions](../../../concise-ch2-cp2-rh/prime-selection/RHProbeWalk.lean#L115) |
| B and equality | [Column identity](../../../concise-ch2-cp2-rh/trace-gap/RHGapPair.lean#L37) · [Estimate](../../../concise-ch2-cp2-rh/trace-gap/RHGapReturn.lean#L22) · [Sharpness](../../../concise-ch2-cp2-rh/trace-gap/RHGapSharp.lean#L23) |
| C and its quantifiers | [Radius](../../../concise-ch2-cp2-rh/trace-radius/RHRadiusInequality.lean#L35) · [Endpoint](../../../concise-ch2-cp2-rh/trace-powers/RHPowersReturn.lean#L60) · [General statement](../../../concise-ch2-cp2-rh/trace-window/RHWindowSolution.lean#L24) · [Constructed model](../../../concise-ch2-cp2-rh/trace-window/RHWindowReturn.lean#L59) |
| Signed observations | [Midpoint](../../../concise-ch2-cp2-rh/hp-return/HNReturn.lean#L40) · [First coefficient](../../../concise-ch2-cp2-rh/hp-coefficient/HVReturn.lean#L35) · [Weights](../../../concise-ch2-cp2-rh/hp-weight/HWReturn.lean#L30) |
