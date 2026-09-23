# Revision notes — September 11, 2026

## Intended scope

The author's requested conclusion is that any geometry satisfying the developed restrictions jointly must be CH2. This is geometric necessity. Construction, existence, or uniqueness of an entire admissible kernel/operator/state realization is not required for that conclusion.

The revised manuscript preserves that objective and states the exact scope of the geometric results it currently proves. It does not represent the outstanding unrestricted coverage step as completed.

The author subsequently authorized an extension connecting the geometric result to the compact-dual kernel. Sections 7–8 now supply that development. The earlier nine-page proposal is archived in `output/fpl-kernel-extension-2026-09-11/before/`; the current version has fourteen pages.

## Material changes

1. Restored the separate FPL title. The extended manuscript now uses the subtitle “Joint closure restrictions and the compact-dual kernel.” The local FPL rewrite had duplicated the foundational DRK title.
2. Made the simultaneous C1–C7 test central. Every condition concerns the same candidate kernel, operator, history, scalar action, and response. Independent conditions need not select the geometry individually.
3. Aligned the datum with the revised DRK foundation: two separate proper-carriage conditions; admitted predecessors; technically well-defined states distinguished from admitted states; `T_K` consistently called an operator. No strict input-to-output inclusion is used.
4. Distinguished the real vertical phase line `L_K` from the entire horizontal response `E_K`. The proposed precise exhaustion conditions are `V_K=L_K` and `E_K=S_K u_K`. This is an explicit mathematical formulation of the intended complete-response requirement, not merely a symbol replacement in the old equality `E_boundary=L_R`.
5. Preserved the scalar argument as a joint theorem. The proof begins with the general quadratic relation `Q_K²=a Q_K+b I`, rather than assuming its linear coefficient vanishes. Exact periodic return forces `a=0` and `b<0`; nonzero cyclic exhaustion over the resulting field forces one complex horizontal line.
6. Distinguished the unnormalized return generator `Q_K` from the normalized complex structure `J_K`. The Euler half-return uses the least period; arbitrary nonprimitive return times need not have a half-return of minus one.
7. Rebuilt the rank-one comparison table with one set of meaningful columns. The CH2 row means geometric survival; it does not claim the construction of a full closure solution. The canonical-line argument is qualified by the actual stabilizer of the whole datum. Complete vertical exhaustion provides the separate quaternionic/octonionic obstruction.
8. Added a geometric recognition theorem for a precisely stated homogeneous common response representation. It identifies the same horizontal module, phase line, central composition bracket, radial action, and Kähler metric.
9. Strengthened the metric calculation: integrability forces the radial action to commute with the horizontal complex structure; Jacobi and Kähler closedness force the relative bracket coefficients and orthogonality of the two complex components. These properties are derived rather than assumed. A possible horizontal rotation of the radial action is retained and shown to have no effect on the metric or complex structure in semidirect coordinates. The normalized standard brackets give CH2 with holomorphic sectional curvature −1.
10. Repaired the phase sign convention. Explained why the alternative bracket `2 Im(z conjugate(w)) Z` pairs the radial direction with `−Z` and uses the stated horizontal metric factors.
11. Replaced unsupported projective-coordinate arguments against CP2 with geometric incompatibility relative to the proved common response structure. The product/bidisk test likewise states which geometric or complete-response property excludes the candidate.
12. Removed redundant RKHS derivations in favor of the revised foundation, while retaining Aronszajn and Paulsen–Raghupathi for the classical context. Added the specific primary solvable-model reference by Hamada, Hoshikawa, and Tamaru.
13. Derived the Cartan compact dual CP2 and distinguished its associated-dual role from selection of the noncompact CH2 response geometry.
14. Introduced the positive determinant line: canonical two-forms on CH2 and anticanonical sections on CP2. The Euler sequence gives the compact bundle O(3). The induced determinant metric fixes the signed fiber norms.
15. Proved a kernel identification theorem using full complex-Jacobian covariance, the determinant of the same geometric metric, normalization at the origin, and polarization. This yields `(1+epsilon<z,w>)^(3epsilon)` without initially assuming a power from the weight tower.
16. Derived both measures from the determinant-line fiber metric and geometric volume. On the noncompact branch those factors cancel, giving normalized Euclidean volume for canonical-form coefficients. On the compact branch they multiply, giving `(20/pi²)(1+|w|²)^(-6)dV`. The latter includes a factor of ten relative to the standard section norm built from Fubini–Study probability volume.
17. Proved reproduction by explicit all-degree monomial norms on the ball and all ten monomial norms of O(3). Positivity, finite/infinite rank, and the kernel metric readout follow directly.
18. Explained the integer-weight family precisely. Weight three is required by the determinant character and by the same fixed Hilbert spaces and norms. Other weights can reproduce other spaces with other norms; they have not thereby been established as DRK solutions.
19. Distinguished the positive cubic compact section kernel from the inverse-cube pairing appearing in older notes. A two-node Gram determinant shows why the latter is not that positive reproducing kernel.

## Exact status of the mathematical claims

- **Proved:** quadratic finite periodic return plus nonzero unital cyclic exhaustion forces `S_K≅C` and `E_K≅C`.
- **Proved in the stated comparison class:** complete standard rank-one boundary response satisfying the joint test forces CH2, up to metric scale.
- **Proved for the specified geometric representation:** the complete simply connected homogeneous Kähler common response is holomorphically isometric, after constant rescaling, to CH2.
- **Proved for the determinant representation:** the signed kernel is uniquely `K_epsilon=B_epsilon^(3epsilon)` under determinant covariance and the stated normalization. It reproduces exactly with the derived measures. The compact branch is a global O(3) section kernel expressed in an affine chart.
- **Still open in this proposal:** deriving such a complete geometric representation, or an exhaustive alternative classification, for every candidate satisfying the full developed closure requirements. Homogeneity and global form are not consequences of first-order cyclicity alone in the supplied argument.
- **Still open for unconditional kernel identification:** showing that the full joint requirements make the maintained kernel transform on the positive determinant line, or imply the equivalent Jacobian covariance. The existence of a natural determinant construction alone is not a proof that intrinsic generation excludes every other tensor representation.
- **Not required by this paper's scope:** existence of a full admissible closure solution, an explicit closure integral witness, or uniqueness of kernel/operator/history.
- **Scale:** the conclusion identifies complex-hyperbolic geometry up to homothety. The coefficient one on the maintained kernel is not used as an unsupported equation fixing physical length units.

The common response and determinant definitions make the representation conditions visible; they are not newly declared axioms of the foundational DRK paper. The next author discussion should focus on how global geometric coverage and determinant compatibility are established by the developed requirements acting together.

## Source baseline

- Published FPL: Zenodo record 20596855, June 8, 2026, downloaded audit copy `20596855__no-free-parameters-hybrid.pdf`.
- Later local FPL source: `/Users/socrates/projects/physics/fpl/papers/no-free-parameters/tex/no-free-parameters-hybrid.tex`.
- Revised companion foundation: `/Users/socrates/Documents/New project 3/drk-foundations-proposed/main.tex`.

The proposal does not modify those sources. No remote publication action has been taken.
