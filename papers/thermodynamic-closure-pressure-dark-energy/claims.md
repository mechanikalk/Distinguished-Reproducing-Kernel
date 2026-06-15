# Claim And Dependency Table

Source imported into the project:

- Original TeX: `/Users/socrates/projects/physics/Thermodynamic_Closure_Pressure_Dark_Energy_v5.tex`
- Original PDF: `/Users/socrates/projects/physics/Thermodynamic_Closure_Pressure_Dark_Energy_v5.pdf`

Project source: `tex/main.tex`

Generated PDF target: `pdf/thermodynamic_closure_pressure_dark_energy.pdf`

## Purpose

This paper identifies dark energy with the branch-scale thermodynamic pressure
required to maintain exact closure over an expanding realized branch.  It is
the global companion to the dark-closure/dark-matter paper: dark matter is a
local second-order radial susceptibility projection, while dark energy is a
branch-scale pressure projection.

## Main Claim Inventory

| Label | Claim | Status | Dependency |
| --- | --- | --- | --- |
| Branch-scale radius | `R_*` is the branch-scale metric representative used to define `V_*(R_*) = (4 pi / 3) R_*^3`. | Definition | Metric branch projection |
| Radial closure tension | `T_K` is the DRK-native energy per unit radial branch length associated with maintaining exact closure. | Definition | Exact closure / thermodynamics |
| Branch-background coupling | Metric projection gives `bar G_K = c^4 / T_K`, with `G_N ~= bar G_K` only in the ordinary weak limit. | Definition / projection identity | Sectoral response / gravity papers |
| Branch closure free energy | `F_K(R_*) = alpha_K T_K R_*`. | Definition | Radial closure tension |
| Thermodynamic normalization | The normalized thermodynamic branch has `alpha_K = 3/2`. | Imported principle | Thermodynamics paper |
| Branch-scale closure pressure | `p_K(R_*) = - alpha_K T_K / (4 pi R_*^2)`, hence `p_K = -3 T_K / (8 pi R_*^2)` when `alpha_K = 3/2`. | Theorem | Branch free energy and volume |
| Dark-energy density | `epsilon_DE = |p_K| = 3 T_K / (8 pi R_*^2)`, and after metric projection `epsilon_DE = 3 c^4 / (8 pi bar G_K R_*^2)`. | Corollary | Closure pressure / metric projection |
| Cosmological-constant representative | Written conventionally as `epsilon_DE = Lambda c^4 / (8 pi bar G_K)`, the branch-scale representative is `Lambda_K = 3 / R_*^2`. | Corollary | Dark-energy density |
| Equation of state | The branch-scale pressure representative has `w_K = p_K / epsilon_K = -1`. | Proposition | Pressure sign and density definition |
| Observational comparison | Using Planck 2018 values gives `R_* ~= 1.66e26 m`, `epsilon_Lambda ~= 5.25e-10 J m^-3`, `T_K ~= 1.21e44 N`, `bar G_K ~= 6.67e-11 m^3 kg^-1 s^-2`, and `Lambda_K ~= 1.09e-52 m^-2`. | Numerical sanity check | Planck 2018 / CODATA |
| Dark matter distinction | Dark matter is local `Pi_met(H_ThetaTheta)`; dark energy is global `p_K(R_*)`. | Interpretation | Dark-closure paper / present pressure law |

## Downstream Impact

This paper should be treated as the dark-energy companion to the dark-closure
load paper.  It keeps dark matter and dark energy distinct: one is local
second-order radial susceptibility; the other is branch-scale thermodynamic
closure pressure.
