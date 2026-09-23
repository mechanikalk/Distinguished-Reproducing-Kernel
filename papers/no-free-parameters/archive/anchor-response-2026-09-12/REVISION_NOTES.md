# Revision notes: complete response and anchor transport

September 12, 2026 - current manuscript: 40 pages.

## Preservation

All 28 source, PDF, build-recipe, documentation and verification files of the preceding 35-page version were copied byte-for-byte to `archive/paired-response-2026-09-12/` before editing. Its `preserved-sha256.json` records their hashes. The 30-, 25- and 14-page versions remain in their existing archives.

## New Section 15

The nine-source TeX manuscript adds `tex/anchor-response-transport.tex`.

1. **All pair content has an intrinsic geometric presentation.** Each regular actual coherent pair is reconstructed uniquely from `(b,c,n)`: its anchor section, complex overlap and unit direction from the anchor to the other endpoint. Kernel contrast determines distance. This is a faithful presentation, not a quotient by anchor motion or section phases.
2. **The complete first response is reconstructed.** The packet records four anchor directions, anchor section phase, contrast rate, relative phase rate, angular phase and a complex horizontal line. Jacobi fields yield explicit endpoint reconstruction for both curvature signs; the relative connection identity gives the actual section phase. All ten real directions are retained by the produced-content response.
3. **Anchor transport preserves the geometric return.** Parallel transport of the relative direction, horizontal transport of the coherent anchor and fixed complex overlap give a canonical lift of anchor motion. It preserves the fiber contact form and intertwines its periodic Reeb flow and geometric horizontal generator. Anchor transport and the specified geometric identification along a Reeb orbit have distinct roles.
4. **The section action is explicit.** The determinant lift of a centered transvection gives the differential expression `L_eta = -eta·partial + <u,eta>(3-epsilon N)`. Its phase, kernel covariance and compact top-degree behavior are calculated. On the negative branch the stated domain is the invariant dense polynomial domain, without a bounded-generator claim.
5. **Curvature couples the retained responses.** The bracket of two moving-anchor horizontal lifts has common phase `F(eta_1,eta_2)` and direction response `-R(eta_1,eta_2)n`. Four explicit curvature responses span common phase plus the entire contact response. A traceless geometric response can occur with zero scalar phase curvature. The calculation concerns infinitesimal curvature, not an unproved exact finite-loop cancellation.
6. **Transport imposes a conditional domain restriction.** If a smooth local domain permits all four anchor lifts, their brackets are tangent as well. Its dimension is at least eight; locally it is saturated by fixed-complex-overlap levels. This is a condition on the domain being tested. It is not claimed to follow from the conjunction C1-C7, and does not impose one contrast on all states.
7. **The joint identification is narrower and more concrete.** A complete response representation and a common geometric return across anchors are now available. What remains is to establish the admitted state content and the roles of all these response components under the full datum. Connection curvature is distinct from ambient higher derivatives of the projection, which remain zero.

## Integration and scope

The abstract, introduction, scope and conclusion now incorporate the complete packet, return-compatible anchor transport and conditional domain theorem. Section 14 points forward to this development. Earlier geometric, determinant-kernel, operator, density, thermodynamic and predecessor results remain in place.

The preserved candidate still has constant admitted coefficient histories and nonzero first response. No unitarity axiom, universal anchor/contrast, or requirement of nonconstant histories is introduced. The new result does not identify the full section generator with the quadratic contact-line generator or prove a full admissible realization. Unrestricted geometric coverage, determinant and thermodynamic-weight selection, intrinsic proper carriage, and the remaining joint response roles retain their stated scope.

The current reading copy is `pdf/no-free-parameters-hybrid.pdf`; `make pdf` builds it. No publication or Lean formalization changes were made. The new exact checks and independent reviews are recorded in `VERIFICATION.md`.
