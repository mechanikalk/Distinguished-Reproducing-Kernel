# Review and revision report

**Sharp Growth of Jacobi Transfers and Finite Prime Traces**  
Karl J. Kreder III · 24 pages · Private editorial record

## Publication assessment

The strongest case for publication is the explicit two-sided product bound at nonreal energy, the complete classification of equality, and the resulting exact optimizer for an allowed set of lengths with a gap. Both independent editorial assessments favored a specialist matrix analysis or spectral theory journal. Neither recommended a leading general journal. The second editor singled out *Linear Algebra and its Applications* as a possible readership. These are simulated editor and referee reports by fresh AI agents. No human journal or referee has evaluated this manuscript here.

The second set of specialist reports recommended minor revision. The final check of the additional equality cases found no mathematical correction needed. I judge the manuscript ready for independent human mathematical review. The publication risks are the breadth of the result, unresolved priority and public reproducibility of the companion development.

The initial working title, *A Sharp Critical-Line Theorem for Finite Prime Traces*, emphasized a conclusion with a short Floquet explanation over the complex numbers. I changed the title and order to bring the quantitative result to the front. The three approved questions remain in the paper.

## What to read

| Question | Result in the final manuscript |
|---|---|
| What does a zero detect? | Proposition 4.2 and Theorem 5.1 distinguish the line implication from the exact midpoint test. Proposition 8.1 identifies the observable part of the doubled matrix with the twisted period. |
| How small can a trace be? | Theorem 6.2 gives the sharp boundary normalization and the one-step equality cases. Theorem 1.2 retains the length. Proposition 3.4 separates fixed-height infima from actual attainment. |
| Which order minimizes growth? | Theorem 1.1 gives both products and all equality cases. Corollary 3.2 solves the even-period minimization at a specified energy for each gap with endpoints of product greater than one. Corollary 3.3 treats the universal asymptotic rate. |
| Where can zeros accumulate? | Theorem 1.3 identifies the union of the allowed bands over an Archimedean field. Corollary 7.3 spells out the first two bands. The finite dyadic estimate works over the larger field class. |
| What follows from the datum? | Appendix A states the two return laws and identifies the precise theorem used from *Hermitian Geometry from Incidence*. Sections 4 and 5 specify a comparison and derive its transfer. Appendix B distinguishes archived Lean results from the new paper proofs. |

In the opening example the norm lists alternating between two and five minimize the trace divided by the square root of the determinant at \(z=\sqrt{10}-1\), up to cyclic shift. The boundary measurement ranks even the two-step examples differently, as shown in §7.3. A general solution for all fixed energies or odd periods is beyond the minimization theorem.

## Section-by-section revision history

The first complete draft was followed by two full passes before blind review. The second review used the rewritten paper. The last targeted review checked the final extension of the equality theorem. The archive preserves each source revision so the reports can be read against their own line numbers.

| Material | First pass | Second pass | After independent review |
|---|---|---|---|
| Abstract and introduction | Made the matrix explicit and introduced the growth question. | Distinguished finite roots, moving parameters and the critical line. | Led with the optimizer and the two-sided bound. Stated signs, gap hypothesis, cyclic uniqueness, and the scope of sharpness. |
| Current and multiplier | Replaced a series of inequalities by an exact square. | Tracked the phase condition and equality over the complex numbers. | Moved the short weighted-shift proof forward to isolate what still needs proof. |
| Stability | Added coefficient bounds and a logarithmic criterion. | Checked the endpoint of the cyclic argument and unbounded large coefficients. | Replaced the estimate by two explicit products for all positive lengths, covering small and large coefficients. Classified all directions of equality and gave the even-period minimizer. |
| Incidence and transport | Separated the two return laws, decoding, and prime steps. | Identified the placement of the parameter and the diagonal interpretation. | Kept the transport derivation in §4. Moved the reconstruction statement and input laws to Appendix A. Specified the choices of observation. |
| Doubled path | Checked visibility and the exceptional vanishing entry before division. | Added cofactor, derivative and simple-root checks, including one step. | Moved the lost-mode example next to its diagram and clarified the free exterior tests. |
| Uniform separation | Wrote the two weights and the remainder explicitly. | Separated the general estimate from the statement about prime lists. | Preserved the independent boundary identity and recorded the shorter derivation from the length bound. |
| Bands | Checked endpoint exclusion and dyadic approximation. | Distinguished moving and fixed parameters and supplied the infinitesimal counterexample. | Applied the product bounds directly to the boundary measurement and compared the two normalizations. Used repeated square roots to draw the samples. |
| Periodic comparison | Derived the one-period resolvent and signed weights. | Compared the constant cell with the published spectral calculation. | Made the change of phase at the boundary explicit and supplied the positive-height hypothesis at real contact. |
| Formal correspondence | Separated general theorems from witnesses and paper arguments. | Checked version identifiers, measurements and the scope of saved replays. | Corrected the attribution of dyadic approximation, explained the two column conventions and the initial exception, and recorded the obstacle to a fresh replay. |

## Independent reports

| Report | Assessment and response |
|---|---|
| [01 · First editor](01-editor.md) | Decline at a leading general journal. The editor suggested a mixed-prime minimizer. The revision proved it for arbitrary allowed lengths with a suitable gap, using the sharp lower product rather than a spacing estimate. |
| [02 · First spectral referee](02-spectral-referee.md) | Major revision for a specialist journal. The suggested common form led to the larger root of a quadratic pencil and a sharp bound for all positive coefficients. The fixed-height parity argument appears in §3.4. |
| [03 · Formal and geometric referee](03-formal-referee.md) | Minor revision. Corrected the analytic comparison and formal attributions. The paper describes archived records. The historical clean build remains unresolved. |
| [04 · Revised spectral referee](04-revised-spectral.md) | Minor revision. Added the positive equality direction for the one-cell quotient and clarified exactly where cyclic alternation applies. |
| [05 · Second editor](05-revised-editor.md) | Decline at a leading general journal. Added the comparison with antinorm methods and worked through the proposed extension of the equality cases to all nonreal energies. |
| [06 · Revised exposition referee](06-revised-exposition.md) | Minor revision. Included the boundary phase, explicit comparison to the measured decay and a numerical distinction between the observables. |
| [07 · Final equality referee](07-equality-check.md) | No corrections required to the extended classification. Final changes after this check concerned wording and exposition. |

## Literature and limits

The [Floquet discriminant](https://www.mat.univie.ac.at/~gerald/ftp/book-jac/jacop.pdf#page=134) explains the line for this spectral problem. A [balanced boundary weight](https://arxiv.org/pdf/0808.1241#page=4) already suggests a short complex proof of the length bound. For the stronger claim the closest comparison found was with [least expansion on a cone](https://msp.org/pjm/1994/166-2/pjm-v166-n2-p07-p.pdf#page=7) and [antinorms for matrix families](https://doi.org/10.1016/j.laa.2020.07.037). The specific questions are which form works for every coefficient at a fixed complex energy and when its equality directions match on successive cells. The search was targeted. It does not establish priority.

No claim relates these finite traces to zeros of the analytic zeta function. No proof singles out this particular crossed test and midpoint observation among all observations on the recovered plane. The manuscript derives the transfer once the comparison is specified. The scalar proofs are self-contained. The passage from the relational datum to a Hermitian plane uses the companion reconstruction theorem.

## Verification and remaining work before a submission

- The [build record](verification.txt) reports the independent clean build from the single-source archive, comparison of every page and internal links, and SHA-256 digests. Both figures are generated in the source. The review archive is separate from the upload sources.
- The [numerical script](check_examples.py) requires Python and NumPy. [Results](numerical-checks.txt) include 21,840 words in minimization tests, 1,692 non-imaginary equality examples, and 1,641 spectral points for the determinant and residue checks. These are consistency checks. The general arguments are algebraic. Extending the tests to coefficients below one also confirmed why the boundary estimate needs its own coefficient hypothesis.
- The [eight inventory checks](saved-inventories.txt) passed using the saved Lean records. The detailed [formal review](03-formal-referee.md) lists the two full source revisions and the historical preparation mismatch. No fresh kernel replay ran. No Lean source changed. The new product bounds and classifications are paper proofs.
- The companion LaTeX source inspected has SHA-256 `41d218bf02033f969c45bf180bba8b17056a625efb3fe22ef8b16829002ff2e5`. Public access to the exact companion and Lean versions remains unconfirmed. A stable public reference and a tested clean bootstrap would strengthen reproducibility. Neither is needed to compile the single-file manuscript.
- Before submission, obtain human specialist review of the priority question and verify author approval of the final text and any required disclosure of AI-assisted drafting and mathematical contributions. Nothing has been submitted or uploaded.

