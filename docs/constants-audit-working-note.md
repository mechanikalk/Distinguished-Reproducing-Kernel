# Constants Audit Working Note

Status: exploratory working note, not a manuscript.

Date started: 2026-05-24.

## Working Principle

DRK should not say that one dimensional constant is fundamental.  The safer
claim is:

```text
No dimensional constant is fundamental.
```

Dimensional constants enter only after the exact closure structure is expressed
in a human measurement system.  In SI language, `ell_P` is the conventional
normalization used to report the closure length scale in meters.  It is not a
primitive DRK input.

The harder question is dimensionless data.  A dimensionless scalar should be
classified as one of:

```text
structural invariant
closure-response spectral value
projection or quotient ratio
branch-state observable
closure-interface threshold
non-constant response functional
open / not yet derived
```

## Status Vocabulary

| Status | Meaning |
| --- | --- |
| Closed structural | Already follows from the FPL/DRK theorem spine or a strong companion theorem. |
| Near-closed structural | The paper argument is in place, but formal integration or a bridge theorem remains. |
| Prototype mechanism | Observed in an exploratory/model layer; useful, but not yet a general theorem. |
| Projection/interface threshold | Not primitive; appears when a closure structure is represented at a scale or through a quotient. |
| Response functional | Should be treated as state/sector dependent, not a constant. |
| Unit normalization | Human unit-system conversion, not a physical invariant. |
| Open spectral target | Requires a closure-response operator/eigenvalue theory not yet built. |

## Current Constant Audit

| Apparent constant or scalar | Standard role | DRK status | Reference / current math |
| --- | --- | --- | --- |
| `c` | Relativistic speed conversion between time and length units. | Unit normalization. | Constants principle in this note; no DRK theorem should treat `c` as primitive. |
| `hbar` | Action/phase conversion. | Unit normalization. | Constants principle in this note; phase/action representation layer remains downstream. |
| `k_B` | Temperature/entropy conversion. | Unit normalization. | Thermodynamics distinguishes exact beta/entropy identities from temperature-side readings: `papers/thermodynamics/claims.md`. |
| `epsilon_0`, `mu_0` | Electromagnetic SI unit constants. | Unit normalization / SI artifact. | No DRK primitive role. |
| `ell_P` | Planck length. | SI normalization of closure length scale, not fundamental. | Boundary-load/reclosure Planck-normalization layer: `papers/finite-boundary-load-cosmological-rebranching/claims.md` BL.9a-BL.9e. |
| `t_P`, `m_P`, `E_P` | Planck time/mass/energy. | Derived SI images once `ell_P` and unit conventions are chosen. | Same Planck-normalization layer: BL.9a-BL.9e. |
| `G_N` | Newton coupling. | Response functional, not a primitive constant; expected form `G(q, qdot, theta, A)` or sector projection. | Generalized-forces target: `papers/generalized-forces/claims.md`; user caution recorded here. |
| Cosmological `Lambda` | Vacuum/cosmological constant. | Branch-state observable or vacuum-sector projection, not primitive. | Vacuum/cosmology references in `docs/reference-set.md`; not yet audited into this note. |
| `H_0` | Present expansion rate. | Branch-historical observable, not constant. | Cosmology/reclosure papers; not a foundational scalar. |
| Complex dimension `n = 2` | Dimension of selected branch. | Closed structural. | FPL dimension forcing: `papers/no-free-parameters/claims.md` 9.1, 13.1. |
| Real dimension `4` | Real dimension of selected branch. | Closed structural. | FPL corollary: `papers/no-free-parameters/claims.md` 13.2. |
| Curvature normalization `K_hol = -1` | Canonical curvature scale. | Closed structural. | FPL curvature forcing: `papers/no-free-parameters/claims.md` 10.1. |
| Metric scale `g_* = (2/3) g_K` | Canonical metric normalization. | Closed structural. | FPL curvature forcing: `papers/no-free-parameters/claims.md` 10.1. |
| Rank-three carrier `V ~= C^3` | Homogeneous carrier rank for `CH^2`. | Near-closed structural. | Finite closure symmetry: `papers/finite-closure-symmetry-ch2/claims.md` FCS.2-FCS.3. |
| Rank-two local frame `E_x ~= C^2` | Finite local frame rank. | Near-closed structural. | Finite closure symmetry: FCS.4-FCS.6. |
| `S(U(3) x U(2))` | Intrinsic compact finite closure symmetry. | Near-closed structural. | Finite closure symmetry: FCS.9-FCS.10. |
| `Z_6` quotient | Center compatibility of `SU(3)`, `SU(2)`, and shared `U(1)`. | Near-closed structural; strongest current particle-physics-relevant scalar. | Finite closure symmetry: FCS.11. |
| Shell growth exponent `2` | Exact-normalized `CH^2` measure growth. | Closed / strong analytic input. | Thermodynamics: `papers/thermodynamics/claims.md` 5.4. |
| `beta_sat = 2` | Saturation inverse-temperature threshold. | Closed structural in thermodynamics. | Thermodynamics: 5.5. |
| `T_sat = 1/2` | Temperature-side saturation value. | Closed after temperature representation. | Thermodynamics: 7.9. |
| `2*pi^2` | Volume/contact coefficient for unit `S^3`. | Near-closed structural in boundary/contact reclosure. | Boundary load: `papers/finite-boundary-load-cosmological-rebranching/claims.md` BL.6-BL.7. |
| Unit projection `eta = 1` | Closure-exhaustive single-branch reclosure projection. | Near-closed structural. | Boundary load: BL.8a, BL.9e. |
| Planck-load factor `alpha = 1` | Reclosure-invariant Planck contact normalization. | Promising but depends on future constants/reclosure layer. | Boundary load: BL.9a-BL.9b. |
| Fine-structure constant `alpha_EM` | Electromagnetic coupling strength. | Open spectral/projection target, now sharpened to `alpha_DRK = g_Q^2/(4*pi*Z_Q)`. | Needs constrained residual scalar stiffness `Z_Q`, source pull-through coefficient `g_Q`, and massless residual scalar projection from `docs/closure-response-mode-math-working-note.md`; not close numerically yet. |
| Electric charge `e` | Charge unit. | Derived/projection quantity, not primitive. | Would be downstream of `alpha_EM`, unit normalization, and `U(1)` response projection. |
| Weak mixing `sin^2(theta_W)` | Electroweak projection angle. | Open projection target. | Requires response-strength theory for the `U(2)`/shared `U(1)` sectors. |
| Gauge couplings `g_s`, `g`, `g'` | Interaction strengths. | Running/projection quantities, not constants. | Finite closure symmetry gives sectors; generalized forces must give response strengths. |
| `Lambda_QCD` | QCD strong scale. | Projection of a closure-interface/admissibility threshold, not primitive. | Likely DRK analogue in thermodynamics-across-scales shell-core crossover plus rank-three carrier response. |
| `Lambda_QCD * ell_P` | Dimensionless QCD scale in Planck units. | Open carrier-interface target. | Needs `SU(3)`/rank-three sector plus crossover theorem. |
| `r_shell/rho = 1/sqrt(2)` | Gaussian `H_qq` radial eigenvalue switch in M16. | Prototype mechanism. | `docs/hqq-shell-core-crossover-working-note.md`; M16 observation: second configuration response tensor `H_qq` for Gaussian inclusion. |
| Fiber/Hopf label `k = +/-1` | Lowest charged angular texture label in stable-excitation search. | Prototype structural label. | `ch2_stable_excitation_search_notes_v20.tex`; point-stabilizer texture sector. |
| Winding label `|n| = 1` | Lowest winding/defect-supported excitation label. | Prototype structural label; candidate primitive defect label. | `ch2_stable_excitation_search_notes_v20.tex`; complex-line stabilizer sector. |
| Transport class `sign(mu^2)` | Guided/characteristic/dispersive transport threshold. | Prototype propagation classifier, not a constant. | `ch2_stable_excitation_search_notes_v20.tex`; transport-stable framework. |
| Mixed texture/winding core exponent `alpha_core = -1 + sqrt(5)` | Prototype core-suppression exponent in mixed texture+winding state. | Prototype spectral/core exponent; not promoted. | `ch2_stable_excitation_search_notes_v20.tex`; mixed-support promotion test. |
| Particle masses in Planck units | Mass spectrum. | Open spectral target. | Requires stable localized closure-response modes. |
| Mass ratios | Dimensionless spectral ratios. | Open spectral target. | Same as above; not close yet. |
| Yukawa couplings | SM mass-coupling parameters. | Likely projection/spectral coefficients, not primitive. | Requires particle/mode theory. |
| CKM / PMNS angles | Flavor mixing angles. | Open response-sector overlap target. | Requires generation/flavor closure-response structure. |
| Neutrino mass ratios | Beyond minimal SM spectrum. | Open spectral target. | Requires particle/mode theory. |
| Strong CP angle `theta_QCD` | CP-violating topological angle. | Open; possible closure-forced suppression target. | No current theorem. |
| Number of generations `3` | Repetition count of matter families. | Open. | Do not identify prematurely with rank-three carrier. |

## Near-Term Closure Targets

1. Structural constants already near the theorem spine:
   `n = 2`, real dimension `4`, curvature `-1`, `g_* = (2/3)g_K`,
   `V ~= C^3`, `E_x ~= C^2`, `Z_6`, `beta_sat = 2`, `T_sat = 1/2`.

2. Interface/admissibility thresholds:
   connect the thermodynamics-across-scales shell-core crossover with the
   `H_qq` Hessian sign/orientation switch from generalized forces.

3. Response functionals:
   treat `G_N`, gauge couplings, and effective interaction strengths as
   state/sector response outputs, not constants.

4. Spectral constants:
   defer `alpha_EM`, masses, mass ratios, and mixing angles until a
   closure-response operator and stable-mode theory exist.

## Running Notes

### 2026-05-24: dimensional constants

Working DRK statement: no dimensional constant is fundamental.  Humans choose
unit normalizations.  In SI conventions, `ell_P` is the conventional image of a
closure length scale in meters, not a primitive DRK datum.

### 2026-05-24: `G` is not a constant

Do not write the constants audit as though Newton's `G_N` is a primitive scalar
to be derived.  The current target is closer to an effective response
functional:

```text
G_eff = G(q, qdot, theta, A).
```

Measured `G_N` would then be a low-energy/branch-local projection of that
functional after SI normalization.

### 2026-05-24: `Lambda_QCD` as closure-interface scale

`Lambda_QCD` should be treated as a represented closure-interface or
carrier-admissibility threshold, not as a fundamental constant.  The likely DRK
analogue is a shell-core crossover threshold in the rank-three carrier sector.
Current references:

- thermodynamics-across-scales: shell-core crossover threshold;
- finite-closure-symmetry: rank-three carrier / `SU(3)` sector;
- generalized-forces: response calculus needed to make the threshold sectoral.

### 2026-05-24: M16 `H_qq` observation

The concrete prototype for a shell threshold came from the second configuration
response tensor in M16:

```text
H_qq = d^2 T_cell / d q d q.
```

For the Gaussian inclusion representative

```text
W(q) = exp(-||q - c||^2 / rho^2),
```

the local closure density produced

```text
H_qq = (1/2) area_cell k_q psi^2 Hess(W),
```

with

```text
Hess(W) = W (4 r r^T / rho^4 - 2 I / rho^2).
```

The radial and tangential eigenvalues split.  The radial eigenvalue changes sign
at

```text
r / rho = 1 / sqrt(2).
```

This gives a dimensionless shell threshold in a smooth representative:

```text
core: isotropic/bulk contraction
shell: radial-vs-tangential eigen-axis split
outer region: saddle-like radial/orthogonal response
```

In the directed variant

```text
W(q) = exp(-||q-c||^2/rho^2 + beta <u, q-c>/rho),
```

the Hessian takes the form

```text
Hess(W) = W (gradE gradE^T - 2 I / rho^2),
```

so the shell becomes anisotropic and biased along the chosen direction.

Caveat: M16 used a smooth Gaussian inclusion, not true material boundary terms.
This is a derivative-supported prototype of boundary-like behavior, not yet a
material interface theorem.

### 2026-05-24: stable-excitation search notes intake

Source inspected:

```text
/Users/socrates/Downloads/ch2_stable_excitation_search_notes_v20.tex
```

This note is useful for the constants audit because it supplies the missing
"stable localized mode" layer.  It does not derive measured constants, but it
organizes the candidate spectral labels that could later replace particle
constants.

Current useful ideas:

```text
stable modes should be property-classified before particle names are assigned;
primitive species are searched by stabilizer-supported geometry;
transport is a realization hierarchy, not automatically a new primitive species;
core type, label type, and propagation role are the first separating observables.
```

The stable stopping point of the search is a three-family prototype taxonomy:

| Prototype species | Support | Intrinsic label | Core type | Current role |
| --- | --- | --- | --- | --- |
| Neutral radial lump | point-supported | neutral | filled core | neutral matter-like ground-sector candidate |
| Lowest charged texture | point-supported texture | `k = +/-1` | suppressed / nodal texture core | conjugate localized pair candidate |
| Lowest winding-supported species | complex-line / defect / tube support | `|n| = 1` | forced nodal / defect core | defect-supported or radiation-bridge candidate |

The note also gives a transport classifier:

```text
mu^2 = m^2 + q^2 - omega^2
mu^2 > 0: localized guided transport mode
mu^2 = 0: marginal / characteristic transport class
mu^2 < 0: dispersive or no localized bound profile
```

For the constants audit, `mu^2` itself should not be treated as a fundamental
constant.  Its sign/value is a propagation-class datum of a represented mode.

The mixed texture/winding calculation produced a prototype regular core
exponent

```text
alpha_core = -1 + sqrt(5).
```

Do not confuse this with the fine-structure constant.  It is a model-level core
exponent for one mixed-support ansatz, currently not promoted to a primitive
constant or species label.

Most important implication for the first target: before trying to close
`alpha_EM`, build the closure-response/stable-mode layer.  The stable-excitation
note suggests what the first mode taxonomy should look like once the `H_qq`
and thermodynamics-across-scales crossover work is connected to particle-like
modes.

### 2026-05-25: constants open-question pass

The open constants questions now have sharper provisional answers:

| Question | Current answer |
| --- | --- |
| Can the M16 `H_qq` shell threshold be stated beyond the Gaussian? | Yes.  The abstract statement is the radial Hessian identity `nabla^2 W = f'' dr tensor dr + f' nabla^2 r`.  The Gaussian `1/sqrt(2)` threshold is one representative, not the universal answer. |
| Can thermodynamics-across-scales identify the same crossover in exact `CH^2`? | Yes at the model-form level.  The closed-form ball profile gives `K_diag(rho)=(1-rho^2)^(-gamma)`, so the decaying overlap weight is `W=(1-rho^2)^gamma=sech(aR)^(2gamma)`.  Its radial sign switch satisfies `tanh(aR_shell)^2 = 1/(2gamma+1)`. |
| Can the rank-three carrier specialize this into a QCD-like threshold? | Plausibly, but the mechanism must combine the carrier response threshold with center/global admissibility.  The scale is a closure-interface projection, not a primitive constant. |
| What owns `alpha_EM`? | Not a bare scalar `U(1)` alone.  The likely owner is the normalized residual scalar projection `Q = A1/6 + Y2/2` after local-frame selection, followed by a response-strength or spectral normalization. |
| What about `theta_QCD`? | The most promising route is global closure/center compatibility in the rank-three carrier sector.  A forced suppression would need a theorem that nonzero topological phase drift violates exact representative-level closure. |

The fine-structure target therefore moves later in the queue:

```text
finite closure symmetry
-> residual scalar projection Q_DRK
-> stable charged response modes
-> response-strength spectral normalization
-> alpha_EM.
```

### 2026-05-28: alpha_EM route sharpened

The closure-response working note now separates the structural scalar channel
from the dimensionless interaction strength.  The shared scalar normalization
and the `Z_6` quotient fix the admissible residual scalar generator and charge
weights, but they do not by themselves compute the fine-structure constant.

Succinct answer:

```text
The fine-structure constant comes from the Green-kernel coefficient of the
massless constrained residual scalar response left after exact CH^2 closure
eliminates independent scalar normalization.
```

More concretely, `CH^2` supplies the rank-three carrier and rank-two local
frame, the shared determinant condition supplies the `Z_6` charge lattice, and
the fine-structure constant is the dimensionless ratio between residual-scalar
source pull-through and residual-scalar stiffness.  It is not the `Z_6` quotient
itself.

This is the strongest current wording for the "only dimensionless constant"
claim:

```text
alpha_EM is not the only dimensionless number in the theory; n=2, Z_6,
beta_sat=2, and 2*pi^2 are dimensionless structural data.  It is the first
candidate non-structural dimensionless response-strength scalar in the
particle-response branch.
```

If the full derivation closes and matches the observed value, it would be
evidence for the `CH^2 -> S(U(3) x U(2)) -> Z_6 -> Q` chain.  The number alone
does not prove `Z_6` or `CH^2`; the proof would be the whole dependency chain
plus the closed calculation of `Z_Q`, masslessness, and `g_Q`.

Current closure-side target:

```text
Q = A1/6 + Y2/2,
alpha_DRK = g_Q^2 / (4*pi*Z_Q).
```

Here `Z_Q` is the long-wavelength stiffness of the constrained residual scalar
operator after eliminating the rejected scalar-drift direction, and `g_Q` is
the source pull-through coefficient for a normalized charged mode.  The
operator-level constraint is the same Schur-complement idea as the current
`beta_Q` calculation, but `beta_Q` is a local fixed-sector inertia coefficient,
not the fine-structure constant.

The first operator-level calculation gives

```text
Z_Q
  =
  [
    (1/36)(4a_Z - 12b_Z + 9d_Z)
    + (1/6)(-2p_Z + 3q_Z)
    + (1/4)r_Z
  ]
  -
  [
    (1/6)(-2a_Z + b_Z + 3d_Z)
    + (1/2)(p_Z + q_Z)
  ]^2
  /
  (a_Z + 2b_Z + d_Z).
```

In the trace-isotropic derivative baseline this reduces to

```text
Z_Q^(0) = (5/6) zeta_0 + (1/4) zeta_2.
```

The source pull-through coefficient has also been reduced to a constrained
source Schur complement.  With primitive source entries `G_C(m)`, `G_L(m)`,
and `G_Y2(m)`,

```text
G_Q^eff(m)
  =
  (1/6)(-2G_C(m) + 3G_L(m))
  + (1/2)G_Y2(m)
  -
  [
    (1/6)(-2a_Z + b_Z + 3d_Z)
    + (1/2)(p_Z + q_Z)
  ]
  *
  (G_C(m) + G_L(m))
  /
  (a_Z + 2b_Z + d_Z).
```

The missing source theorem is:

```text
G_Q^eff(m) = g_Q Q_DRK(m)
```

for normalized charged modes in the first exact residual scalar sector.
Equivalently, neutral representatives must have `G_Q^eff=0`, and the first
charged representatives should obey

```text
g_Q = -G_Q^eff(e) = (3/2)G_Q^eff(u) = -3G_Q^eff(d).
```

Next calculation: in the first quotient-linear primitive source model,

```text
G_C(alpha)  = g_C c_alpha,
G_L(alpha)  = g_L ell_alpha,
G_Y2(alpha) = g_2 k_alpha,
```

with

```text
s_Z = Z_QS/Z_SS,
A_C = -1/3 - s_Z,
A_L =  1/2 - s_Z,
A_Y =  1/2,
S_alpha = A_CG_C(alpha)+A_LG_L(alpha)+A_YG_Y2(alpha),
```

source universality reduces to the two coefficient equations

```text
A_Y g_2 = A_L g_L,
A_C g_C = -(2/3) A_L g_L,
```

and then

```text
g_Q = 2A_L g_L = 2A_Y g_2 = -3A_C g_C.
```

In the trace-isotropic/common-source baseline, `s_Z=0`,
`g_C=g_L=g_2=g_*`, and the first computable alpha target becomes

```text
Z_Q = (5/6)zeta_0 + (1/4)zeta_2,
g_Q = g_*,
alpha_DRK =
  g_*^2/(4*pi*((5/6)zeta_0 + (1/4)zeta_2)).
```

So the next calculation has reduced the numerical problem to three primitive
closure inputs in this baseline: `g_*`, `zeta_0`, and `zeta_2`.  The current
corpus has source and stiffness worksheets, but it does not yet provide
numerical values for those three inputs.

The new theorem ladder is:

```text
ResidualScalarGeneratorNormalization
-> ExactScalarConstraintElimination
-> ResidualScalarMasslessMode
-> SourcePullThrough
-> CoulombProjection
-> FineStructureClosureFormula.
```

This gives the practical next steps:

1. Compute the primitive derivative stiffnesses `zeta_0`, `zeta_2` or the full
   six entries `a_Z,b_Z,d_Z,p_Z,q_Z,r_Z`.
2. Prove whether `K_Q^eff(k)` has a massless long-wavelength branch
   `Z_Q |k|^2 + O(|k|^4)`.
3. Compute the primitive source entries `G_C`, `G_L`, `G_Y2` for a normalized
   stable charged mode and prove source universality
   `G_Q^eff(m)=g_Q Q_DRK(m)`.
4. Only after those are known, compare
   `alpha_DRK = g_Q^2/(4*pi*Z_Q)` with the measured fine-structure constant.

The QCD-scale target moves earlier:

```text
H_qq shell/interface response
+ rank-three carrier center compatibility
+ representation length/energy map
-> Lambda_QCD-like carrier-interface projection.
```

## Remaining Open Questions

1. What is the exact curvature-normalized value of `a` in `rho=tanh(aR)`?
2. Is the canonical `CH^2` exponent fixed to `gamma=3` in the current theorem
   spine, or should it remain a stored Bergman power-law exponent?
3. Promote the residual scalar projection `Q = A1/6 + Y2/2` from quotient
   bookkeeping to a theorem of the finite closure symmetry paper.
4. Which stable modes carry nonzero `Q_DRK` weight?
5. Can exact closure forbid nonzero rank-three topological phase drift, giving
   a route to `theta_QCD = 0` or near-zero?
