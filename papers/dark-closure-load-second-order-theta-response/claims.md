# Claim And Dependency Table

Source imported into the project:

- Original TeX: `/Users/socrates/projects/physics/Dark_Closure_Load_Second_Order_Theta_Response_v10.tex`
- Original PDF: `/Users/socrates/projects/physics/Dark_Closure_Load_Second_Order_Theta_Response_v10.pdf`

Project source: `tex/main.tex`

Generated PDF target: `pdf/dark_closure_load_second_order_theta_response.pdf`

## Purpose

This paper places the galaxy-scale dark-matter inference inside the radial
response hierarchy of exact closure.  The first radial response
`R_Theta = D_Theta T_K` supplies the ordinary radial metric representative,
while the second radial response `H_ThetaTheta = D_Theta D_Theta T_K` supplies
an induced metric-visible source after projection.  The induced source is
called dark closure load.

## Main Claim Inventory

| Label | Claim | Status | Dependency |
| --- | --- | --- | --- |
| Imported response sectors | Exact closure resolves the directions `q`, `u`, `A`, and `Theta`. | Imported | A Sectoral Response Calculus for Exact Closure |
| Radial response hierarchy | `R_Theta`, `H_ThetaTheta`, and higher radial derivatives are sectoral closure responses before metric projection. | Imported / specialized | A Sectoral Response Calculus for Exact Closure |
| Branch-background coupling | Galaxy-scale metric projection uses the branch-background effective coupling `bar G_K`, with local weak-branch recovery of Newtonian coupling only after projection. | Imported | Sectoral response calculus / gravitational structure |
| Weak metric-source projection | `Pi_met(H_ThetaTheta)` is defined in the weak scalar representative as the effective source residual `(4 pi bar G_K)^-1 Delta Phi_Theta - rho_b`. | Definition | Radial response hierarchy / weak scalar projection |
| Induced dark closure load | `rho_Theta^(2) := Pi_met(H_ThetaTheta)` is the induced second-order radial metric source. | Definition | Weak metric-source projection |
| Constant susceptibility obstruction | A constant local second-order radial susceptibility only renormalizes the first-order coupling and cannot produce a radial halo profile. | Proposition | Effective Poisson representative |
| Susceptibility-source equivalence | The nonlinear radial susceptibility equation is equivalent to the effective Poisson source equation with residual source `rho_Theta^(2) = (4 pi bar G_K)^-1 div((1-mu) grad Phi_Theta)`. | Proposition | Weak metric-source projection |
| Low-response closure saturation | In the exterior low-response regime, exact closure forces `mu(x) ~ x`, equivalently `g ~ sqrt(a_Theta g_b)`. | Imported theorem | Closure-saturation analysis / sectoral response calculus |
| Flat exterior rotation curves | For an isolated exterior baryonic source, the low-response law gives asymptotically constant circular speed. | Theorem | Low-response law |
| Baryonic Tully-Fisher | The same exterior law gives `v_f^4 = bar G_K M_b a_Theta`. | Corollary | Flat exterior law |
| Induced exterior source | The metric-visible induced source scales as `rho_Theta^(2)(r) ~ v_f^2/(4 pi bar G_K r^2)`. | Theorem | Effective Poisson representative |
| Radial acceleration relation | The observed radial acceleration relation is interpreted as the branch profile of the radial susceptibility function. | Phenomenological interpretation | Low-response transition function |
| Weak-lensing amplitude | In the weak no-slip scalar representative, `rho_Theta^(2)(r) ~ v_f^2/(4 pi bar G_K r^2)` gives `Sigma_Theta(R) ~ v_f^2/(4 bar G_K R)` and deflection amplitude `alpha_Theta ~ 2 pi v_f^2/c^2`. | Proposition | Metric projection / induced exterior source |

## Downstream Impact

This paper is the natural dark-sector companion to the sectoral response,
gravity, and Einstein-spacetime papers.  It imports the radial response
hierarchy, closure-saturation law, and `bar G_K` rather than reintroducing
gravitational coupling or dark matter as primitive structure.
