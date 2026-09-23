# Revision notes: explicit section-state candidate

September 12, 2026 - current manuscript: 30 pages.

## Preserved versions

The preceding 25-page operator extension is preserved byte-for-byte in `archive/operator-extension-2026-09-11/`, with its PDF, TeX, Makefile, documentation and verification files. The 14-page geometry-and-kernel version remains in `archive/geometry-kernel-2026-09-11/`. Neither source snapshot was revised. Their original notes record the previous geometric, kernel and operator developments.

## New Section 13

The seven-source TeX manuscript adds `tex/section-state-candidate.tex`. This section replaces a merely unspecified content action with a concrete candidate to test against the joint datum.

1. **Both outputs are calculated.** For proposed section states `Sigma_a=(K,a)`, the action is `T_K^sec(Sigma_a)=(C_K,Sigma_{P_K a})`, where `C_K` is the exact kernel-composition integral and equals `K`. The projection acts on the same established section representation. This is a calculated pair-valued candidate; its interpretation as intrinsically admitted whole states remains a question.

2. **All coefficient predecessor domains are classified.** A nonempty coefficient domain has admitted predecessors and successors under this action exactly when it is a subset of the reproducing space. Every such history is constant. This satisfies the predecessor condition; no nonconstant-time-evolution requirement is introduced. The first differential across reproduced section variations is the identity, while higher ambient Frechet derivatives vanish.

3. **Complete section variation is retained.** The unrestricted section tangent has amplitude, scalar phase, and a complex orthogonal complement. The unit-section sphere is an explicit candidate restriction, not an additional closure axiom. Its horizontal dimension is nine on the compact branch and infinite on the negative branch. Identifying that entire horizontal response with the required complex line fails exhaustion. This is a conditional exclusion of that identification, not an exclusion of the kernel or every state representation.

4. **Coherent response is explicit.** For actual kernel vectors `e_z=K(.,z)/sqrt(K(z,z))` and `a=e^(i theta)e_z`, the linear-first inner product gives phase `d theta-A`, curvature `-F`, and pullback Hilbert metric `(d theta-A)^2+(3/4)g`. The coherent-circle family has five real tangent dimensions, with a horizontal complex two-plane. Its first and second curve responses are calculated at the origin for both signs. The Hilbert-norm remainder is justified through orthogonal homogeneous kernel terms. Nonzero second curve response comes from the curved state embedding, not a nonzero second ambient derivative of the projection.

5. **Pointed geometric response supplies a complex line.** Relative to a carried anchor, the kernel contrast determines the frame-independent one-form `A^(o)=A-d theta(z,o)`, equivalently `A^(o)(v)=-dE_o(Jv)`. On a regular contrast level, its horizontal kernel is a complex line and its geometric phase line is `R J grad_g E_o`. The Reeb field is `D i z/(3 rho^2)`, with period `6 pi rho^2/D`. Once the anchor and current point are given, their level is determined; no extra free radius is introduced.

6. **An anchor can be carried by the same action.** In the two-section presentation `Sigma_(a,b)=(K,a,b)`, the candidate applies `P_K` to each content component. With coherent `b=e_o`, it reproduces the anchor as well. Its predecessor-domain proof applies componentwise. Choosing this state format and distinguishing its two roles remains a proposal. A calculation holding the anchor fixed cannot silently omit independent anchor variation when claiming a complete response.

7. **The joint test is explicit.** Table 3 separates the calculated facts from the remaining common identification across C1-C7. The section's scalar phase, the coherent-circle fiber, and the geometric central/level phase are kept distinct. Correct tangent dimensions do not identify these objects or prove that a chosen level is the entire response of the admitted whole-state action.

## Integrated changes and scope

The abstract, introduction, scope and conclusion now describe the explicit candidate and pointed geometric calculation. The manuscript remains based on the requirements acting in conjunction. The geometric and determinant-kernel sections, existing operator/entropy results and thermodynamic formulas are unchanged.

The new result is a defined and analyzed `T_K^sec`, not a proof that it is the full DRK `T_K`. The remaining identification concerns the intrinsic state format and admitted domain, proper kernel carriage, and the relationship between the geometric phase/line and the complete return-channel response. Global geometric coverage, determinant selection and carried thermodynamic weight also retain their previous stated scope.

The current reading copy remains `pdf/no-free-parameters-hybrid.pdf`; `make pdf` from this paper folder builds it. No publication or Lean formalization changes were made.
