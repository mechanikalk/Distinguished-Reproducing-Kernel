# Revision notes: full two-section response and geometric return

September 12, 2026 - current manuscript: 35 pages.

## Preservation

Before editing, all 25 current source, PDF, build-recipe, documentation and verification files of the 30-page section-state version were copied byte-for-byte to `archive/section-state-2026-09-12/`. Its `preserved-sha256.json` records the file hashes. The earlier 25-page and 14-page versions remain preserved in their existing archives.

## New Section 14

The eight-source TeX manuscript adds `tex/paired-section-response.tex`.

1. **Complete pair response.** Both coherent endpoints and both actual section phases vary. The ten-dimensional family is immersed, its full produced-content response is the identity, and its direct-sum Hilbert metric is explicit. The metric records the response; it does not introduce a relative-weight or unitarity axiom.
2. **Overlap and connection are distinguished.** The complex overlap has rank two on the regular locus, leaving eight first-order invisible directions. The relative connection has curvature `-F_z+F_w`, whereas the overlap phase differential is locally exact. Common active phase is a nonzero state variation, not a passive frame change. A transverse endpoint variation has zero first overlap response and a nonzero second response.
3. **Carried data define contact fibers.** The intrinsic map `(a,b) -> (b,<a,b>)` has rank seven and three-dimensional fibers. On each fiber, minus the first section's phase connection is the pointed contact form. The fiber has a Reeb line and one complex horizontal line. Different states may carry different anchors and contrasts; a universal numeric contrast is unnecessary.
4. **All remaining directions are accounted for in an exact sequence.** The full pair response retains seven directions transverse to those fibers: anchor motion, common section phase, relative phase, and contrast. The radial contrast response can already play the bulk role developed earlier. Merely counting it is not a boundary-exhaustion failure. The complete state-response identification remains to be supplied jointly.
5. **The geometric return and its transport are explicit.** The contact Reeb flow is the centered rotation with rate `kappa=D/(3 rho^2)`. Along its orbit, the centered geometric horizontal line has an identification invariant under changes between standard isometric signed charts. Its generator is `Q_geom=kappa J`, a quadratic periodic action cyclic on one complex line. This transport is specified; it is not silently identified with Levi-Civita transport or the whole-state return channel.
6. **The same return has a distinct section lift.** Coordinate rotation acts on sections through the Euler generator `-i kappa N`. A coherent orbit contains degrees 0 through 3 on the compact branch and every nonnegative degree on the negative branch. Its full section generator has no real quadratic annihilator. The generator domain on the negative branch is stated explicitly, and the orbit Fourier components prove the obstruction analytically.
7. **The joint test has a precise remaining target.** The contact flow preserves the complex overlap and its phase. It is different from pure scalar section phase, the full lifted section action, and the identity closure differential. The two obstructions concern specific proposed identifications; they do not exclude the kernel or another intrinsically admitted representation. The next construction must establish the admitted domain and the roles of all responses together.

## Integration and limits

The abstract, introduction, scope and conclusion now incorporate these results. Section 13 points forward to the full moving-anchor calculation. The earlier geometric, determinant-kernel, density, thermodynamic and predecessor results remain in place.

The manuscript develops an explicit candidate and derives its geometric response; it does not assert a full admissible solution. Unrestricted geometric coverage, selection of the determinant representation and thermodynamic weight, intrinsic proper carriage, and the complete state/return-channel identification retain their stated scope. No publication or Lean formalization changes were made.

The reading copy is `pdf/no-free-parameters-hybrid.pdf`; `make pdf` builds it. New checks and independent reviews are recorded in `VERIFICATION.md`.
