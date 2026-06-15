# Claim Table: Finite Boundary Load and Cosmological Reclosure

Source TeX: `tex/main.tex`

Source PDF: `pdf/finite_boundary_load_and_cosmological_rebranching.pdf`

## Role

This is Stage 1 of the downstream cosmology sequence. Its job is to make the
single-branch mathematical layer publishable before the Manyverse and inflation
papers are refined.

Dependency order:

```text
FPL exact closed-state data
-> exact response nondegeneracy and thermodynamic zero-temperature exclusion
-> metric branch death obstruction
-> closure-forced boundary/contact reclosure
-> standard spherical contact residue
-> saturated S3 boundary/contact load
-> radius-selection law
-> closure-exhaustive unit projection
-> projected branch-background coupling Gbar_K and reclosure-invariant Planck normalization
-> physical correspondence to Big-Bang-like branch release
```

## Formal Claims

| ID | Claim | Status | Lean target |
| --- | --- | --- | --- |
| BL.1 | Exact closure is imported in FPL form `T_K(Sigma)=(K,Sigma')` with `K` properly contained in `Sigma'`. | imported | `Drk.Papers.Common.Reproduction` |
| BL.2 | The realized branch imported from FPL is canonically normalized `CH^2`, with normalized overlap and contrast inherited from `K`. | imported | FPL selection modules |
| BL.3a | Exact response nondegeneracy says every exact closed-state representation has at least one nonzero active closure channel. | imported theorem interface | FPL boundary/closure modules |
| BL.3b | Thermodynamic zero-temperature exclusion says exact zero-temperature, zero-response states are not finite exact equilibria. | imported theorem interface | `Drk.Papers.Thermodynamics.Interpretation`; `ThirdLawInterpretationData.third_law_temperature` |
| BL.4 | A metric-resolved branch has active response channels `(T,rho,dTheta,dvartheta)` and normalized response size `R_B(t)`. | definition | `Drk.Papers.Cosmology.BoundaryLoad` |
| BL.5 | A zero-response metric-death endpoint is not an exact metric-resolved closed-state representation when BL.3a-BL.3b are available. | conditional theorem | `Drk.Papers.Cosmology.BoundaryLoad` |
| BL.5a | Boundary/contact completeness says every non-metric-active exact continuation through metric death is represented by a boundary/contact closure state. | imported theorem interface | FPL boundary/contact modules |
| BL.5b | Closure persistence plus metric-death obstruction and BL.5a force boundary/contact reclosure. | theorem | `Drk.Papers.Cosmology.BoundaryLoad` |
| BL.5c | The imported boundary/contact residue is standard spherical, so a closure-persistent exact continuation has an `S3_R` contact representative. | imported theorem interface plus corollary | `ExactNormalizedMeasureData.boundaryContactResidue_standard`; FPL boundary/contact modules |
| BL.6 | A radius-`R` S3 contact representative has contact measure `2*pi^2*R^3`. | formalizable | `Drk.Papers.Cosmology.BoundaryLoad` |
| BL.7 | Boundary/contact load satisfies `E_partial(R)=2*pi^2*tau_K*R^3`. | proved in paper | `Drk.Papers.Cosmology.BoundaryLoad` |
| BL.8 | If `E_obs = eta * E_partial(R_c)`, then `R_c = (E_obs/(2*pi^2*eta*tau_max))^(1/3)`. | proved in paper | `Drk.Papers.Cosmology.BoundaryLoad` |
| BL.8a | Closure-exhaustive single-branch reclosure forces unit projection `eta = 1`; otherwise residual load, side-branch load, or closure loss remains. | theorem in paper | `Drk.Papers.Cosmology.BoundaryLoad` |
| BL.9 | For partial observed targets, `eta_obs = M_obs*c^2 / E_partial(R_c)` is an accounting ratio, not a reclosure efficiency. | diagnostic | `Drk.Papers.Cosmology.BoundaryLoad` |
| BL.9a | Any universal local quantum-gravitational saturated contact-load density has Planck scaling `tau_max = alpha * tau_P`, with `tau_P = c^7/(hbar*Gbar_K^2)` and dimensionless `alpha > 0`. | dimensional proposition | prose/formal constants layer |
| BL.9b | Reclosure-invariant preservation of the Planck contact unit forces `alpha = 1`, hence `tau_max = tau_P`. | theorem in paper | future constants/reclosure layer |
| BL.9b.1 | The projected branch-background gravitational coupling is `Gbar_K = <G_K(q,u,A,Theta)>_{mu_*}`, with `G_N ~= Gbar_K` only after local weak-field projection. | definition | future constants/reclosure layer |
| BL.9b.2 | In a reclosure-invariant class with fixed phase/quantum normalization and invariant contact length, `Gbar_K` is common to every complete branch; otherwise the represented Planck length drifts. | corollary in paper | future constants/reclosure layer |
| BL.9c | Under reclosure-invariant Planck normalization, boundary load has Planck-cell form `E_partial(R)=N_partial(R)*E_P`, where `N_partial(R)=2*pi^2*(R/ell_P)^3`. | corollary in paper | future constants/reclosure layer |
| BL.9d | In a closure-exhaustive reclosure class preserving the Planck unit and dimensionless contact capacity, every complete released branch has the same mass `M_br=N_partial*m_P`. | corollary in paper | future constants/reclosure layer |
| BL.9e | Assigning a complete successor branch only `eta*N_partial*E_P` is equivalent to Planck-load drift `alpha=eta`, so Planck-unit invariance forces `eta=1`. | corollary in paper | future constants/reclosure layer |
| BL.10 | Reclosure-invariant Planck load density gives a femtometer-scale radius when the critical-density observable-universe mass is used as a provisional complete-branch sanity check under unit projection. | numerical sanity check with script | `calculations/radius_selection.py` |
| BL.11 | A Big-Bang-like origin is interpretable as metric-branch release from saturated boundary/contact closure. | physical correspondence | prose, not first Lean core |

## Publishability Goals

Stage 1 should now be brought to FPL/thermodynamics style:

- keep the FPL state-level closure import throughout;
- keep `metric branch death` as the formal obstruction layer;
- import boundary/contact completeness from the FPL boundary layer and use it
  inside the closure-forced reclosure theorem;
- import the standard spherical contact-residue theorem so the `S3`
  representative is not an unconstrained choice;
- reserve `heat death`, `Big Bang`, and `rebranching` for correspondence language;
- split the old tautological thermodynamic obstruction into exact response
  nondegeneracy plus thermodynamic zero-temperature exclusion;
- keep S3 load and radius selection as the main proved mathematical payload;
- separate projected `Gbar_K`, Planck scaling, reclosure-invariant Planck normalization, and the
  femtometer sanity check;
- make unit projection part of exact single-branch reclosure;
- state equal branch mass only inside a reclosure-invariant class preserving
  Planck unit and contact capacity;
- treat non-unit projection only as observed-sector accounting unless a later
  Manyverse cover theorem proves global unit projection by shape, overlap, and
  timing;
- keep the reproducible numerical script synchronized with the paper table;
- update the bibliography and references once the thermodynamics source is stable.

## Lean First Pass

Start with BL.6-BL.9:

- formal S3 contact measure;
- boundary-load functional;
- radius-selection algebra;
- unit-projection theorem for closure-exhaustive single-branch reclosure.

The paper-level imports are BL.3a, BL.3b, BL.5a, and the standard spherical
contact-residue part of BL.5c. Keep BL.10-BL.11 outside the first formal core.
