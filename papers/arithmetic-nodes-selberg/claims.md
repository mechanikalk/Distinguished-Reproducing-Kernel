# Claim status

Review scope: the supplied 29-page `primes_sriram.pdf`, June 2026. Source page numbers below refer to that version. This is a mathematical audit, not a Lean verification.

| Source claim | Status | Reason / required repair |
|---|---|---|
| Proposition 3.4, p. 4: all Gaussian denominator classes occur | Established | For nonunit q use p=(1,0); the unit class occurs at the origin. |
| Theorem 5.1, p. 6: two ordered unit-trivial factorizations characterize irreducibles | Established | Ordinary irreducibility in the Gaussian denominator monoid. |
| Theorems 6.2–6.3, pp. 6–7: Euler product and Dedekind identification | Established in Re(s)>1 | Absolute lattice-sum convergence, unique factorization, and the PID ideal/class bijection. |
| Theorem 8.1, p. 8: zeta_Q(i)=zeta L(chi_-4) | Established | Correct ramified, split, and inert factors. |
| Theorem 9.1, p. 8: Gaussian critical-line theorem implies RH | Correct conditional statement | L(chi_-4) has no poles that could cancel a zeta zero in the strip. |
| Theorem Targets 10.1 and 11.2, pp. 11–12 | Open construction | Need actual operator, domain, determinant, and convergence theorem. Locally uniform convergence plus a nonzero limit gives the precise finite-packet implication. |
| Section 12.1, p. 14: arbitrary node operator self-adjoint automatically on CP2 | Unsupported / false as a general principle | Compactness of the base is not self-adjointness or compact resolvent for an unspecified operator. |
| Literal compact kernel (1+<z,w>)^-3, p. 14 | Not positive definite | Two-point Gram determinant at 0 and (1/2,0) is -61/125. |
| Section 12.2, p. 14: scalar CP2 degeneracy (ell+1)^2 | Incorrect | Correct scalar multiplicity is (ell+1)^3; metric scaling does not change it. |
| Theorem 12.2, p. 14: forward-shift Euler determinant | Not established; fails the natural realization | Every finite coordinate compression is nilpotent with det(I-T)=1. On counting l2 the infinite shift is noncompact. |
| Theorem 12.5, p. 15: zeta zeros are determinant zeros | Incorrect reciprocal inference | If det(I-T)^-1=zeta, zeros of zeta would be poles of det(I-T). |
| Lemma 12.3, p. 15: Gram normalization removes N(pi)^-1 | Unsupported | Actual diagonals depend on numerator gaps; the lifted shift on full nodes is not defined. |
| Corollary 12.4 and Remark 12.8, pp. 15–17: local unitarity assembles globally | Fails for the displayed shift | A unilateral shift is not surjective; the sum contains cross terms. UFD does not replace a sum by a unitary product. |
| Theorems 12.5–12.7, pp. 15–16: critical-line theorem and conjunction | Unproved | Depend on the failed determinant, normalization, and operator-identification steps. |
| Theorem 13.2, p. 18: two-level coprimality spectrum iff prime, n>=2 | True; supplied proof needs repair | Connected regular graph with only two adjacency eigenvalues is complete. Proof supplied in the review. |
| Proposition 13.4, p. 19: equivalent reduction to Fermat/Miller–Rabin | Incorrect equivalence | Carmichael number 561 passes every coprime Fermat base but phi(561)=320. |
| Proposition 13.7, p. 20: direct coprimality polynomial identity | True as a value-size characterization | Does not yield the AKS small-modulus theorem or fast running time. |
| Proposition 14.3, p. 21: spectral restatement of Goldbach | Correct restatement after repaired primality proof | Existence of a good pair is still the Goldbach assertion. |
| Proposition 14.6, pp. 21–22: existence of prime summand pair from coincident node | Unproved | Existence of the ambient node/fiber does not prove the required subset is nonempty. |
| Section 15, pp. 22–23: denominator zeta singles out CH2 | Not shown by projected arithmetic | Same Gaussian denominator monoid occurs in every complex ball dimension >=1 after the Gaussian locus is chosen. |

## Results proved in this review

1. Every finite coordinate compression of the displayed norm-increasing shift has determinant one after subtracting from the identity.
2. In the natural counting Hilbert space the bounded shift for Re(s)>1 is noncompact.
3. The literal proposed compact-side scalar kernel fails positivity on two points.
4. Gaussian Poisson summation gives the exact entire completion and functional equation, including the factor 1/4 from Gaussian units.
5. A specified self-adjoint operator with Hilbert–Schmidt resolvent and the exact logarithmic-derivative identity would imply the Gaussian critical-line theorem. This is a **conditional implication**, not existence of that operator.
6. Locally uniform limits of appropriately normalized finite Hermitian characteristic polynomials preserve real zeros. Raw positive Gram packets cannot represent both signs of the target's zero ordinates in the linear spectral parameter.
7. The two-eigenvalue primality criterion has a repaired elementary graph proof.

## Remaining decisive statement

Construct the geometric arithmetic operator H and prove the identity labeled `eq:bridge` in `tex/main.tex` (equation (23) in the current PDF), with all domain, Schatten-class, continuation, and zero-free-normalization hypotheses. The stable reference is the label `eq:bridge`; consult the PDF if equation numbering changes. No such construction is supplied by the two reviewed papers.

The September 17 follow-up now constructs several concrete operators and proves their identities. See [operator-construction-claims.md](operator-construction-claims.md). It proves an exact obstruction for the fixed inverse-kernel candidate; the decisive zeta-zero identity remains open.

## Corrected manuscript additions

`tex/revised_article.tex` adds a positive cosine kernel, an all-degree Jensen/Hermite matrix equivalence, the Gaussian Guinand–Weil explicit formula and positivity equivalence, and conditional spectral reconstruction with multiplicities. These are proved representations and equivalences, not a proof of their universal positivity condition.

The actual Gaussian kernel's degree-two Jensen inequality is proved by the rational certificate in Appendix A: `3 M1^2 - M0 M2 > 3/10^6`. Degrees 3–8 have only numerical diagnostics in this workspace. The all-degree and all-test-function conditions remain unproved.

## Full enriched reconstruction and arithmetic bridge

The following claims concern the new retained tensor construction, not the literal compact kernel audited in the original-source table above.

| New claim | Status | Scope / remaining condition |
|---|---|---|
| Product kernels `K_(s+t)=K_s K_t` induce `Delta=M*`, `M Delta=I` | Proved | Positive RKHS structures and the exact kernel product, including constants, are the hypotheses. |
| `Psi -> (M Psi,Q Psi)` is unitary onto the product space plus `ker M`, with `Q=I-Delta M` | Proved | The inverse is `(f,r) -> Delta f+r`; all tensor states are retained. |
| Compact weights `1+2=3` give a complete `18=10+8` reconstruction with determinant one | Proved and checked by exact arithmetic | Both summands and the entire 18-dimensional unitary coordinate matrix are explicitly constructed over `Q(sqrt(2),sqrt(3))`. The determinant-one statement uses the specified basis orientation. No rank-ten truncation is imposed. |
| Complete finite packet cutoffs retain determinant one | Proved for direct sums of these packet coordinate maps | No ordinary determinant of an infinite unitary is inferred. Infinite arithmetic dynamics and convergence remain separate. |
| A square-integrable enriched feature map gives positive trace-class `T=J*J` and exact cyclic/Gram-volume identities | Proved implication | The feature map, measure, and square-integrability estimate must be supplied for the desired arithmetic operator. |
| All equalities `Tr(T^m)=c_(m-1)` imply `det(I+wT)=G(w)/G(0)` | Proved conditional bridge | One independently defined operator must satisfy the identities for every `m>=1`; the arithmetic matching remains unproved. |
| Integrated enriched Gram determinants equal the theta coefficient ratios `a_m/a_0` | Equivalent sufficient matching target; unproved for the desired construction | Original volume factors from determinant normalization must be retained. |
| The full enriched reconstruction alone identifies the completed-zeta spectrum | Not established | A unitary reconstruction preserves information and adjoints but does not choose a generator or its trace moments. |

See `tex/revised_enriched_bridge.tex`, labels `thm:enrichedreconstruction` and `thm:enrichedtracebridge`, and `notes/trace-moment-bridge.md`. The exact finite script is `scripts/check_compact_tensor_contraction.py`; its result is `results/compact-tensor-contraction.json`. The full remainder addresses dimension retention. The unresolved issue is the all-order arithmetic identification, not loss of the eight remainder states.
