# Revision notes: dual composition and restricted transport

September 12, 2026 - current manuscript: 45 pages.

## Preservation

All 31 source, PDF, build-recipe, documentation and verification files of the preceding 40-page version were copied byte-for-byte to `archive/anchor-response-2026-09-12/` before editing. Its `preserved-sha256.json` records their hashes. The 35-, 30-, 25- and 14-page versions remain in their existing archives.

## New Section 16

The ten-source TeX manuscript adds `tex/dual-and-restricted-realizations.tex`.

1. **The existing eight-dimensional level has a geometric interpretation.** A fixed-overlap pair is the orthonormal complex-frame bundle over the signed geometry. Its fiber is `U(2)`, containing four frame directions over four anchor directions. The coherent line supplies the determinant datum, and the previous anchor transport is the induced frame connection. This is an identification of existing content, with no new unitarity axiom.
2. **A compact-dual composite is explicit.** The tensor-product kernel on `CH2 x CP2` reproduces exactly. Its normalized contrast, curvature and metric split into the two branch contributions. The associated projective bundle also supplies a compact-dual fiber over `CH2`. Neither construction is automatically the earlier fixed-overlap state level: its `U(2)` fiber is not `CP2`, and the standard equivariant orbit map has rank at most three. The projective completion is fiberwise; its base remains noncompact.
3. **Equal contrast gives a quadratic relative return.** For `q = exp(2E/3)`, the two normalized geometric Reeb rates are `1/[3(q-1)]` and `q/[3(q-1)]`. Their difference is exactly `1/3`. On the complex Hom line between the two horizontal lines, the induced generator is `J/3`, with minimal polynomial `x^2 + 1/9`, period `6 pi`, and cyclic action on every nonzero vector. Independent complex-linear anchor transports intertwine it.
4. **The relative action is distinguished from full return.** At `6 pi` both branch directions acquire the same phase, which cancels in Hom but generally moves both underlying states. Their simultaneous geometric orbit returns precisely for rational `q`; if `q = m/n` in lowest terms, its least period is `6 pi (m-n)`. The full direct-sum horizontal action has two distinct weights and a quartic minimal polynomial. Matching, admitted relative content and completeness of the Hom channel remain questions for the joint datum.
5. **Restricted response retains the bulk geometry.** Fixing the actual anchor section and the relative overlap phase gives an intrinsic four-dimensional leaf with free contrast and direction. The first endpoint identifies it with the regular signed geometry. Its full section metric is the coherent phase square plus `3g/4`; its canonical projective metric is exactly `3g/4`. Radial response and contact levels remain. This calculation does not declare actual phase changes to be gauge.
6. **Some nonzero transport is possible in a smaller domain.** A carried curve with a horizontal anchor section and fixed overlap gives an integrable `I x S3` domain that retains all contact directions. By contrast, a nonzero complex-radial anchor rule together with all contact-fiber variations generates all four anchor directions through brackets, restoring the eight-dimensional bound. Allowing every transverse anchor velocity also saturates the bound. The retained variations must be tested together.
7. **A separate state equivalence can relate the proposals.** Fixing relative phase and explicitly identifying common section phase leaves `(w,E,n)`, with dimension eight. On the negative branch it is the punctured tangent bundle, which admits the stated fiberwise projective completion. This is a new state proposal requiring a justified equivalence; it is not a relabeling of the existing fixed-overlap frame level. Its projective infinity collapses the Hopf circle.

## Integration and scope

The abstract, introduction, roadmap, scope and conclusion now include both constructive possibilities. Section 15 points forward to this development. Earlier geometric, determinant-kernel, operator, density, thermodynamic, predecessor and full-response results remain in place. Hatcher's textbook is added for the compact-dual topology comparison.

The eight-dimensional theorem alone selects neither proposal. A dual composite must identify its coupling, admitted state content and complete response. A restricted realization must identify its admitted domain and the standing of carried content. These requirements act in conjunction on the same construction. No universal numerical contrast, phase or radius, nonconstant predecessor history, or independent unitarity requirement is introduced. The full admissible operator `T_K` remains to be identified.

The current reading copy is `pdf/no-free-parameters-hybrid.pdf`; `make pdf` builds it. No publication or Lean formalization changes were made. Exact checks and independent reviews are recorded in `VERIFICATION.md`.
