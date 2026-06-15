# Claim And Dependency Table

Source PDF: `pdf/Thermodynamics_Across_Scales-1.pdf`

Initial FPL extension workspace. The theorem inventory has not yet been
extracted.

Likely first dependencies:

- `Drk.Papers.Thermodynamics`
- exact `CH^2` contrast profile;
- exact-normalized canonical family;
- shell-core crossover threshold.

## H_qq / Exact CH^2 Crossover Intake

| ID | Target | Status | Depends on |
| --- | --- | --- | --- |
| TAS.S1 | Replace the Gaussian inclusion representative by the closed-form `CH^2` radial overlap weight.  Current ball-profile form: `K_diag(rho)=(1-rho^2)^(-gamma)`, so the decaying weight is `W_gamma(rho)=(1-rho^2)^gamma`. | working target | closed-form Bergman power-law profile |
| TAS.S2 | Convert `rho` to curvature-normalized geodesic radius `R` by `rho=tanh(aR)` and compute `W_gamma(R)=sech(aR)^(2gamma)`. | normalization target | curvature normalization `K_hol=-1` |
| TAS.S3 | Prove the exact radial sign-switch condition `tanh(aR_shell)^2 = 1/(2gamma+1)` for the decaying power-law weight. | theorem target | radial Hessian identity |
| TAS.S4 | Insert the exact `CH^2` Hessian of distance to separate radial, Hopf, and horizontal tangential susceptibility magnitudes. | theorem target | complex-hyperbolic Hessian geometry |
| TAS.S5 | Supply the Navier-Stokes dominant-balance concentration template: the shell/core dominance calculation may guide the selected critical channel, but the fluid route still needs `ExactThermodynamicConcentrationControl`, channel separation, and critical-channel coverage before global use. | cross-paper theorem target | `ExactThermodynamicConcentrationControl`; `ExactThermodynamicChannelSeparationAudit`; `ExactThermodynamicCriticalChannelCoverageAudit` in the Navier-Stokes paper |
