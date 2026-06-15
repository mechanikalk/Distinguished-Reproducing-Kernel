# Claim Table: Particle Tracks as Inverse Closure Projections

Source TeX: `tex/main.tex`
Source PDF: `pdf/main.pdf`

## Role

Reads the closure-to-real projection $\Pi$ off worked bubble-chamber track data (both ends known:
identified particle + momentum + track geometry), rather than deriving it cold. Companion to the
projection-methodology paper (double slit) and the particles paper. Establishes the
reciprocal->real inverse-transform structure for *propagating* modes (tracks), and applies it to the
decay kink.

Strategy (set by Karl): read the *mechanism* off a known input/output example (not fit), explain it,
then test on held-out tracks. Same logic as reading e^{-iGX} off the double slit.

Key correction baked in: CH^2 is RECIPROCAL space, so a track is the INVERSE projection of a closure
mode, not an identity map. The curvature relation p=qrB is the Fourier CONJUGACY of the transform
(momentum <-> real-space scale), not a direct identity. (An earlier identity-plus-constant reading
missed this inverse.)

## Formal Claims

| ID | Claim | Status |
| --- | --- | --- |
| PT.1 | A magnetic field is not external: it is background phase-connection curvature F=dA_bg over the configuration sector q (the static spatial part of the Maxwell phase curvature). B <-> F. It couples to a test mode only through the phase sector, entering the projection as a phase. | principle (Bfield) |
| PT.2 | The field enters the inverse transform as a minimal-coupling phase: kernel e^{-iGX} -> e^{-i[GX + n_A Phi_bg(X)]}, forced by the field being a phase-sector configuration. | construction |
| PT.3 | The curved track is the stationary-phase support of the inverse transform. Stationarity forces the reciprocal momentum G_0 to rotate at constant rate dG_0/ds = -n_A F, tracing a circle of radius r = p/(n_A F) = p/(qB). | theorem (curve) |
| PT.4 | p=qrB is the Fourier conjugacy of the reciprocal->real inverse transform (momentum p conjugate to real-space curvature scale r), NOT an identity. Radius from stationary phase (kernel exponent); ionization envelope from the measure dmu_*. | remarks |
| PT.5 | Pi for a charged track: transport momentum -> momentum (identity, origin paper); phase winding n_A in Z -> charge q=n_A e; phase curvature F -> B (Tesla). The ONLY normalization is the charge quantum e, already implied by winding quantization. Calibrated on one worked track (r=0.056m, B=1.7T -> p=28 MeV/c). | calibration |
| PT.6 | A decay is a reciprocal-space mode split: G_pi = G_mu + G_nu. | construction |
| PT.7 | The neutrino is the u-Theta null mode (massless, neutral n_A=0, null): carries reciprocal momentum G_nu but projects to NO track (no minimal-coupling phase, no contrast envelope). | proposition (nu), uses particles paper |
| PT.8 | The kink is the real-space image of the momentum split: sin theta_kink = |G_nu_perp|/|G_mu|. A kink exists iff G_mu != G_pi iff an invisible mode carried off G_nu != 0. | theorem (kink) |
| PT.9 | The kink PROVES an invisible emitted mode, which is necessarily a null neutral mode (only n_A=0, zero-contrast carries momentum while projecting to no track). The framework's neutrino is exactly such a mode -> the invisible-neutrino kink is predicted, not fitted. | corollary (proof) |

## Validation logic

- TRAIN: the curved track fixes Pi as the inverse transform + one normalization (charge quantum e).
- HELD-OUT TEST (passes structurally): the decay kink follows with no new input -- inverse transform
  of a reciprocal mode split, invisible neutrino = the predicted null mode.

## Pair production (positron) -- second worked example, DONE

| ID | Claim | Status |
| --- | --- | --- |
| PT.10 | Charge SIGN = signed phase winding n_A. Conjugation reverses winding (arg Phihat -> -arg), so particle/antiparticle = conjugate windings n_A = ∓1. In the transform dG_0/ds = -n_A F, so opposite winding -> opposite curvature. e- and e+ curve opposite ways in one field. | theorem (sign) |
| PT.11 | Photon = pure-A null mode (Theta-decoupled gauge-neutral U(1)_Q), net winding n_A=0, zero contrast -> no curvature, no bubbles -> NO track. Carries G_gamma but invisible. Same null mechanism as neutrino, phase sector instead of radial. | construction |
| PT.12 | Pair production G_gamma = G1+G2 conserves winding 0=(-1)+(+1) -> forces a conjugate (particle+antiparticle) pair. Trackless null parent + two opposite-curvature daughters = "V from nowhere." Threshold E_gamma > 2 m_e = null momentum converting to two rest-contrast (massive) modes. | theorem (pair) |
| PT.13 | **Energy sharing P(z) from the KERNEL, not imported phase space.** Conservation fixes the kinematic phase (common to all z), so z-dependence is the MEASURE on the partition: P(z) ∝ z^3(1-z)^3 · S(z), where z^3(1-z)^3 is the 4-real-dim ball phase space (rho^3 per daughter, peaks symmetric z=1/2) and S(z) is the (1-rho^2)^-4 shell skew favoring a deep (large-fraction) daughter. Net: flatter than phase space, asymmetric tails lifted. | proposition (Pz) |
| PT.14 | Opening angle theta ~ m_e/E_gamma, from the daughters' rest-contrast (cosh^3 mass) over the photon reciprocal momentum; the measure sets the transverse spread at the rest-contrast scale. | proposition (Pz) |

Pair production = the INVERSE of the kink (kink: visible->invisible neutrino; pair: invisible->visible
pair). Same Pi, run in reverse, no new input. Two held-out tests passed in one event (charge sign +
null photon).

## Spiral (energy loss) -- third worked example / held-out test, DONE

| ID | Claim | Status |
| --- | --- | --- |
| PT.15 | Spiral = r(s)=p(s)/(qB) with p(s) decreasing. WHY p decreases is derived from closure, not assumed: the chamber medium is a dense background of charged modes; the test mode transports through it and at each interaction transfers a quantum of reciprocal momentum delta_G to a medium mode (conserving total G, same exchange as kink/pair). So dp/ds = -Gamma(s), Gamma = reciprocal-momentum deposit rate >= 0. | proposition (visibility) |
| PT.16 | **Visibility IS momentum deposit.** The deposited reciprocal momentum is exactly what excites the medium modes into the contrast/bubble envelope read by dmu_*. So the track is visible BECAUSE it loses momentum: ionization (bubble density) = deposit rate Gamma = -dp/ds; curling = r(s)=p(s)/(qB). A zero-deposit mode (Gamma=0) is invisible -> precisely the null modes (neutrino, photon). Unifies the two previously-separate readings of Pi: curvature (stationary phase) and ionization envelope (measure) are ONE process. | proposition (visibility) |
| PT.17 | One axis -- deposit rate Gamma -- orders the whole zoo: spiral = heavy-deposit (curls to a stop as p->0); near-straight beam track = light-deposit (large p); null modes = zero-deposit (invisible). | corollary of PT.16 |
| PT.18 | Spiral shape: constant fractional loss (Gamma ∝ p, dense medium) -> p=p0 e^{-s/l} -> logarithmic spiral; constant absolute loss -> Archimedean. Either way winds inward monotonically, terminates at a point (p->0, thermalized). Pitch set by measure-weighted overlap of test mode with medium mode density (same dmu_* overlap family as P(z), kink angle) -> spiral pitch is a predictive readout of medium density. | proposition (shape) |
| PT.19 | **Human-units bridge = the deposit rate dp/ds, resting on exactly TWO fundamental links (Karl):** (i) an ENERGY link (closure contrast / radial depth Theta, mass∝cosh^3 -> joules) and (ii) a TIME link (one DRK reproduction cycle of T_K -> seconds). Every other unit is built from these two + charge quantum e: length=(cycle)x(transport rate); momentum=(energy)/(speed); B in Tesla = phase curvature F in units of e^-1. dp/ds is closure-native (reciprocal momentum per reproduction step); turning it into MeV/c per metre (measured dE/dx) IS applying the energy link + cycle link. Spiral SHAPE is closure-derived; its CALIBRATION to dE/dx is the energy-and-cycle normalization -- the same two constants that fix every dimensionful prediction. | remark (humanunits) |

Spiral passes with NO new Pi -- the curved-track transform with a varying p, the variation being the
same reciprocal-momentum exchange as the decays, the bubbles being the same measure readout. All three
held-out tests (kink, pair production, spiral) pass via the single Pi read off the curved track.

## Open / next

- Exact P(z) skew exponent and full angular distribution: need the constrained-partition integral
  ∫ e(x) prod_i e^{-iG_i x} dmu_* (multi-daughter analog of the double-slit channel amplitude
  f_i(G)=∫e_i e^{-iGx}dx). FORM P(z)∝z^3(1-z)^3 S(z) and qualitative shape (asymmetric-favoring)
  are derived; exact exponent is the concrete computation this sets up.
- Numerical kink angle: same partition integral, two-body.
- Exact spiral deposit rate Gamma (-> exact pitch, log vs Archimedean): the measure-weighted overlap
  of the test mode with the medium mode density. Same dmu_* overlap family as above. SHAPE derived;
  exact Gamma is the concrete computation.
- The two human-unit constants (energy link, DRK-cycle/time link) themselves: calibrating the spiral
  dp/ds to a measured dE/dx is one instance of fixing them. (Cross-cuts the whole framework -- these
  two + e are the only dimensionful inputs.)

## Data source

CERN 2m bubble chamber teaching set (S'Cool LAB / Woithe-Schmidt-Naumann 2018, CC BY 4.0):
liquid hydrogen, B=1.7 T, 24 GeV/c proton beam. Identified e, e+, p, pi+, mu+ tracks; p=qrB worked
numerically. pi+ -> mu+ -> e+ decay chain with kink geometry. The worked example is the Rosetta stone.
