# Claim And Dependency Table

Source PDF: `pdf/Einstein_Spacetime.pdf`

Initial FPL extension workspace. The theorem inventory has not yet been
extracted.

Likely first dependencies:

- semiclassical Hamilton-Jacobi sector;
- closure-compatible Einstein-value metric sector;
- reconstruction/deformation package.

## Radial-Metric / Branch-Coupling Revision

Revised TeX source: `tex/main.tex`

Generated PDF target: `pdf/einstein_spacetime_gbar_revision.pdf`

This revision replaces the bare import of an "Einstein-value metric sector"
with the completed upstream chain:

| ID | Claim | Status | Dependency |
| --- | --- | --- | --- |
| ES.G1 | *A Sectoral Response Calculus for Exact Closure* supplies `R_Theta = D_Theta T_K` and the branch-background coupling `bar G_K`. | revised import | generalized-forces |
| ES.G2 | The gravity paper supplies the closure-compatible canonical lift of `RadMet(Theta)` and Einstein trace-weight selection. | revised import | gravitational-structure |
| ES.G3 | The reconstruction package may not introduce an independent gravitational constant at the spacetime layer. | revised theorem | exact non-projective closure |
| ES.G4 | The covariant source correspondence uses `(8 pi bar G_K / c^4) T_{mu nu}`. | revised theorem | force-response metric projection |
| ES.G5 | The locally measured `G_N` is a weak-field empirical approximation to `bar G_K`. | interpretive postulate | generalized-forces |
