# Claim Table: Metric Branch Death And Finite Boundary Load

Source TeX: `tex/main.tex`

Source PDF: `pdf/finite_boundary_load_and_cosmological_rebranching.pdf`

## Role

This is Stage 1 of the downstream cosmology sequence. Its job is to make the
single-branch mathematical layer publishable before the Manyverse and inflation
papers are refined.

Dependency order:

```text
FPL exact closed-state data
-> thermodynamic zero-response obstruction package
-> metric branch death obstruction
-> saturated S3 boundary/contact load
-> radius-selection law
-> physical correspondence to Big-Bang-like branch release
```

## Formal Claims

| ID | Claim | Status | Lean target |
| --- | --- | --- | --- |
| BL.1 | Exact closure is imported in FPL form `T_K(Sigma)=(K,Sigma_cl)` with `K` properly contained in `Sigma_cl`. | imported | `Drk.Papers.Common.Reproduction` |
| BL.2 | The realized branch imported from FPL is canonically normalized `CH^2`, with normalized overlap and contrast inherited from `K`. | imported | FPL selection modules |
| BL.3 | A thermodynamic zero-response obstruction package excludes exact closed-state representation when all active metric-response channels vanish. | imported theorem package / interface | future thermodynamics module |
| BL.4 | A metric-resolved branch has active response channels `(T,rho,dTheta,dvartheta)`. | definition | `Drk.Papers.Cosmology.BoundaryLoad` |
| BL.5 | A zero-response metric-death limit is not an exact closed-state representation when BL.3 is available. | conditional theorem | `Drk.Papers.Cosmology.BoundaryLoad` |
| BL.6 | A radius-`R` S3 contact representative has contact measure `2*pi^2*R^3`. | formalizable | `Drk.Papers.Cosmology.BoundaryLoad` |
| BL.7 | Boundary/contact load satisfies `E_partial(R)=2*pi^2*tau_K*R^3`. | proved in paper | `Drk.Papers.Cosmology.BoundaryLoad` |
| BL.8 | If `E_obs = eta * E_partial(R_c)`, then `R_c = (E_obs/(2*pi^2*eta*tau_max))^(1/3)`. | proved in paper | `Drk.Papers.Cosmology.BoundaryLoad` |
| BL.9 | For fixed observed energy and load density, `R_c(eta)=R_c(1)*eta^(-1/3)`. | proved in paper | `Drk.Papers.Cosmology.BoundaryLoad` |
| BL.10 | Planck-normalized load density gives femtometer-scale radii for standard observable-universe mass estimates when branch-projection efficiency is unity. | numerical calibration with script | `calculations/radius_selection.py` |
| BL.11 | A Big-Bang-like origin is interpretable as metric-branch release from saturated boundary/contact closure. | physical correspondence | prose, not first Lean core |

## Publishability Goals

Stage 1 should now be brought to FPL/thermodynamics style:

- keep the FPL state-level closure import throughout;
- keep `metric branch death` as the formal obstruction layer;
- reserve `heat death`, `Big Bang`, and `rebranching` for correspondence language;
- turn the thermodynamic obstruction into a named imported package;
- keep S3 load and radius selection as the main proved mathematical payload;
- demote the Planck/femtometer calculation to a conditional calibration;
- keep the reproducible numerical script synchronized with the paper table;
- update the bibliography and references once the thermodynamics source is stable.

## Lean First Pass

Start with BL.6-BL.9:

- formal S3 contact measure;
- boundary-load functional;
- radius-selection algebra;
- efficiency-radius scaling.

Treat BL.3 as an imported theorem package until the thermodynamics layer has a
canonical Lean interface. Keep BL.10-BL.11 outside the first formal core.
