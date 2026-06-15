# Claim And Dependency Table

Source PDF: `pdf/inflation_from_drk.pdf`

## Upstream Dependencies

- Exact closed-state law: `T_K(Sigma)=(K,Sigma')`, with `K` a proper subset of `Sigma'`.
- Fixed Point Law geometry selection: the canonically normalized realized branch is `CH^2`.
- Finite-boundary-load theorem: saturated `S^3` boundary/contact load is `E_partial(R_c)=2*pi^2*tau_K*R_c^3`, with unit projection for exact complete-branch reclosure and projected branch-background coupling `Gbar_K`.
- Manyverse covering theorem: persistent reorigin nodes admit threshold finite-multiplicity radiation/contact support, terminal separation for post-transition photonic overlap, and global unit projection.
- Generalized forces response decomposition: closure response sectors include phase/connection, angular/projective, transport, and radial/load directions.

## Principal Claims

| ID | Claim | Role | Dependencies |
| --- | --- | --- | --- |
| I1 | Threshold support at a reorigin node prevents zero-support failure but does not determine newborn internal branch data. | Proposition | Manyverse threshold cover |
| I2 | An `S^3`-only gate is a pre-radiative saturated contact phase in which internal photon data are not yet admissible. | Definition | Boundary/contact reclosure |
| I3 | The expanding `S^3` gate can be parameterized by contact saturation, but this is not branch-internal metric time. | Definition | `S^3` gate load |
| I4 | Gate factorization maps old and external support to boundary/contact load, boundary-load anisotropy, and pre-transition internal photon data. | Definition | `S^3` gate load |
| I5 | A photon-isolating gate sets the pre-transition internal photon component to zero. | Definition | Gate factorization |
| I6 | In an internal-time-free photon-isolating gate, external overlap support is not absorbed during the gate; it accumulates as boundary/contact load and boundary-load anisotropy. | Proposition | I3-I5 |
| I7 | Clean-branch isolation follows from photon-isolating gate factorization and the absence of an internal absorption channel. | Theorem | I2-I6 |
| I8 | Inflation is the closure-isolation interval that routes external support through canonical `S^3` boundary load before ordinary radiation appears internally. | Corollary | I7 |
| I8a | Gate response sectors are inherited from *A Sectoral Response Calculus for Exact Closure*: angular/projective `q`, transport/internal time `u`, phase/connection `A`, and radial/metric load `Theta`. | Definition | sectoral response calculus |
| I8b | Derivative blocks `H_ab = D_b D_a T_K` are branch-admissible only when their induced curvature demand at `R_c(s)` is below the invariant closure bound `ell_*^-2`. | Definition | Generalized forces response decomposition, closure contact unit |
| I8c | The `S^3` contact gate is the full contact representative supported by phase/connection and angular/projective derivative blocks; separate `S^1` or `S^2` stages are not part of the cosmological gate theorem. | Definition / remark | I8a-I8b |
| I8d | Full `CH^2` release occurs at the first gate parameter where the contact-gate, transport/time, and radial/metric derivative blocks are below `ell_*^-2` and the gate compactness is below one. | Definition | I8a-I8c, I11-I14 |
| I9 | The `CH^2` transition introduces branch-internal metric time, ordinary photons, and causal propagation. | Definition | Fixed Point Law geometry selection |
| I10 | The inflation-transition radius is `R_CH2 = R_c(s_CH2)`, the contact radius at metric release, not a radius measured by preexisting internal metric time. | Definition | I3, I9 |
| I11 | The effective gravitational radius `R_grav(s)=2*Gbar_K*E_rel(s)/c^4` is the trapping radius of the releasable load in the branch-background metric projection. | Definition | Metric-release obstruction, projected `Gbar_K` |
| I12 | Gate compactness is `C_gate(s)=R_grav(s)/R_c(s)`; trapped stages have `C_gate >= 1`, while release-admissible stages have `C_gate < 1`. | Definition | I10-I11 |
| I13 | `CH^2` release occurs at the first compactness crossing, not by solving the boundary-load formula a second time. | Definition | I12 |
| I14 | Full `CH^2` release is not admissible while `C_gate >= 1`. | Proposition | I9-I13 |
| I15 | Release-time boundary anisotropy is boundary/contact data before transition and may enter the metric branch only as initial data at release. | Proposition | I4-I14 |
| I16 | Ordinary photonic interaction is allowed after the `CH^2` transition, subject to Manyverse terminal center separation. | Proposition | Manyverse post-transition photonic admissibility |
| I17 | The branch-release map sends saturated `S^3` boundary/contact load to a realized metric branch with internal radiation and early massive/timelike carriers. | Definition | `S^3` gate, `CH^2` transition |
| I18 | Pre-radiative necessity follows when external support is admitted but pre-transition photon inheritance is forbidden. | Proposition | Threshold support, photon isolation |
| I19 | Complete gate projection is one for an exact complete-branch release law in a reclosure-invariant class. | Theorem | Finite-boundary-load unit projection, Manyverse global unit projection |
| I20 | Low-mode CMB effects are conditional release-time boundary-memory residuals, not direct observation of other-branch light and not photon absorption during inflation. | Conjecture | Gate anisotropy, release transfer |

## Remaining Formalization Targets

- Model gate factorization as a typed interface between support sectors and branch-output sectors.
- Distinguish contact-saturation parameterization from branch-internal metric time.
- Prove no pre-transition absorption from internal-time-free gate expansion plus photon isolation.
- Prove clean-branch isolation from the photon-isolating gate property.
- Formalize closure response sectors inherited from *A Sectoral Response Calculus for Exact Closure*.
- Define derivative-block curvature admissibility relative to `ell_*^-2`.
- Formalize the `S^3` contact gate and `CH^2` release without independent `S^1` or `S^2` radii.
- Define the effective gravitational radius and gate compactness.
- Define the `CH^2` transition radius as the first compactness crossing.
- Prove no full metric release while gate compactness remains at least one.
- Define release-time boundary anisotropy at the `CH^2` transition.
- Prove pre-radiative necessity from threshold support plus photon isolation.
- Model complete gate projection separately from partial observational-sector fractions.
