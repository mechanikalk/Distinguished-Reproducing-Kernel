# Claim And Dependency Table

Source PDF being revised: `/Users/socrates/projects/physics/Gravitational_Structure.pdf`

Revised source: `tex/main.tex`

Generated PDF target: `pdf/gravitational_structure_radial_metric_revision.pdf`

## Purpose Of This Revision

The original gravity paper introduced a closure-compatible metric gravitational
sector after the semiclassical Hamilton-Jacobi branch.  That route was
compatible with the rest of the DRK stack, but it made the metric sector feel
imported.

This revision inserts the missing bridge from *A Sectoral Response Calculus for Exact Closure*:
the radial/modulus projection `Theta` and its exact response
`R_Theta = D_Theta T_K` define the source-side radial sector before any
metric representative is chosen.  The gravity paper then studies the canonical
Hamilton-Jacobi completion of the radial-metric projection sector.

## Main Claim Inventory

| Label | Claim | Status | Dependency |
| --- | --- | --- | --- |
| Imported realized branch | Exact closure selects `(Sigma, g_*) ~= CH^2` with exact normalization. | Imported | Fixed-point / normalization papers |
| Imported semiclassical law | The branch carries `partial_t S + |grad S|^2_{g_*} = 0`. | Imported | Semiclassical paper |
| Imported response directions | The full closure update `T_K(Sigma) = (K, Sigma')` resolves directions `q, u, A, Theta`. | Imported | Generalized forces paper |
| Radial response hierarchy | `R_Theta`, `H_ThetaTheta`, and `T_ThetaThetaTheta` are exact closure derivatives before metric projection. | Imported | Generalized forces paper |
| Branch-background coupling | The radial-metric projection imports `bar G_K := <G_K(q,u,A,Theta)>_{mu_*}` as the scalar metric coupling, with `G_N ~= bar G_K` only after local weak-field calibration. | Imported | Generalized forces paper |
| Radial-metric origin | Any closure-compatible metric gravitational representative must factor through the radial response sector. | New bridge | Generalized forces paper |
| Canonical metric lift | The gravitational canonical sector is the Hamilton-Jacobi/cotangent completion of `RadMet(Theta)`. | Revised | Semiclassical + forces papers |
| Unique quadratic form | Exact normalization forbids scalar rescaling of the induced canonical quadratic Hamiltonian. | Preserved | Original gravity paper |
| DeWitt-type theorem | Ultralocal spatially diffeomorphism-covariant metric quadratic forms are DeWitt type. | Preserved | Original gravity paper |
| Einstein trace selection | Constraint closure selects the Einstein trace weight. | Preserved, clarified | Original gravity paper / ADM-HKT logic |
| Einstein-sector HJ equation | The completed radial-metric sector satisfies the Einstein-value Hamilton-Jacobi form with radial metric potential representative `V_Theta[h]`. | Revised | DeWitt + constraint closure |

## Downstream Impact

The Einstein spacetime paper should eventually import the closure-selected
canonical completion of the radial-metric projection sector, rather than an
unexplained "Einstein-value metric sector."  It should also import `bar G_K`
as the scalar branch-background metric coupling, keeping it distinct from the
DeWitt supermetric and Einstein tensor.
