# DRK-First Regularity Program

This paper should not pursue a standard-PDE-only proof path. Without a new
DRK mechanism, the project reduces to the classical three-dimensional
Navier-Stokes regularity problem, whose known energy method does not control
vortex stretching. The DRK route is therefore not optional background; it is
the proposed source of the missing structure.

## Source Papers To Use

The Navier-Stokes paper should be read as downstream of four DRK pillars.

| Source | Ingredient for Navier-Stokes |
| --- | --- |
| Fixed Point Law | Exact non-projective state law `T_K(Sigma) = (K, Sigma')`, proper closed-state containment, normalized overlap, contrast, phase split, and canonical `CH^2` branch. |
| A Sectoral Response Calculus for Exact Closure | The response hierarchy of `T_K` along `q`, `u`, `A`, and `Theta`: first responses `R_a`, Hessian blocks `H_ab`, and third responses `T_abc`. |
| Thermodynamics | Exact-normalized measure, admissible evolution kernels, mass preservation, entropy monotonicity, saturation, and exact thermodynamic identities. |
| Thermodynamics Across Scales | Dominant-balance scale logic: scale changes should change term dominance inside the exact law, not introduce a separate coarse-grained law. |

Current import status:

- Fixed Point Law has a developed theorem/Lean ladder and is treated as the
  upstream exact-closure source.
- A Sectoral Response Calculus for Exact Closure currently supplies response-hierarchy vocabulary and the
  likely answer-space around `H_qq`, but its local claim ledger remains
  intake-level.
- Thermodynamics has theorem-bearing exact-normalized and entropy-monotonicity
  interfaces; the fluid-sector pushforward estimate is still open.
- Thermodynamics Across Scales supplies the dominant-balance template, while
  its shell-core/OU mechanisms are not yet imported as closed Navier-Stokes
  estimates.

## Core Bottleneck

For vorticity `omega = curl u`, smooth incompressible Navier-Stokes gives

```tex
\partial_t \omega + (u\cdot\nabla)\omega
= (\omega\cdot\nabla)u + \nu\Delta\omega .
```

The obstruction is the stretching term

```tex
(\omega\cdot\nabla)u .
```

Energy dissipation controls `||u||_2` and the time integral of
`||nabla u||_2^2`, but it does not by itself prevent concentration of
`||omega||_\infty`, high Sobolev norms, or continuation-critical quantities.

## Candidate DRK Mechanisms

### 1. Configuration Hessian Core/Shell Control

The strongest concrete simulation lead so far is the `H_qq` closure layer
observed in M16. The relevant object is the second configuration response

```tex
H_{qq} = \frac{d^2 T_{\mathrm{cell}}}{dq\,dq}.
```

In the basic closure plots this was the layer rendered by the primary and
secondary eigen-axes.  The diagnosis matters because the same core/shell
pattern did not come from the simpler `R_q`, `H_qTheta`, or `H_ThetaTheta`
channels.

In the M16 smooth inclusion representative, the radial weight was

```tex
W(q)=\exp(-||q-c||^2/\rho^2),
```

and the local closure density produced

```tex
H_{qq}
= \frac12\,\mathrm{area}_{\mathrm{cell}}\,k_q\,\psi^2\,\mathrm{Hess}(W).
```

For the Gaussian radial weight,

```tex
\mathrm{Hess}(W)
=
W\left(\frac{4rr^T}{\rho^4}-\frac{2I}{\rho^2}\right).
```

The general radial mechanism is broader.  For `W(q) = F(s)`,
`s = ||q-c||^2`,

```tex
\lambda_{\mathrm{rad}}=4sF''(s)+2F'(s),
\qquad
\lambda_{\mathrm{tan}}=2F'(s),
```

and the abstract shell condition is

```tex
2sF''(s)+F'(s)=0.
```

Lean records this as `RadialClosureHessianEigenSplit`,
`RadialClosureShellThreshold`, and
`radialClosureHessian_shell_condition`, with the Gaussian M16 formulas as a
specialization.

This has two natural eigendirections:

- radial;
- tangential/orthogonal.

Near the center, both directions are dominated by the negative isotropic term
`-2I/rho^2`, giving bulk-like contraction. Farther out, the radial rank-one
term `4rr^T/rho^4` can flip the radial eigenvalue while the tangential
eigenvalue remains negative. Thus `H_qq` changes character:

- core: mostly isotropic contraction / bulk curvature;
- shell: radial and tangential eigen-directions split;
- outer region: saddle-like radial-versus-orthogonal behavior.

In the accelerating or directed variant,

```tex
W(q)
=
\exp(-||q-c||^2/\rho^2+\beta\langle u,q-c\rangle/\rho),
```

so

```tex
\mathrm{Hess}(W)
=
W(\nabla E\nabla E^T-2I/\rho^2).
```

The rank-one `gradE gradE^T` term makes the shell anisotropic and biases the
eigen-axis switch along the prescribed direction.

Interpretation: `H_qq` is showing curvature/susceptibility of closure density,
not a flow field. The shell appears where the second spatial response changes
sign or orientation, which resembles a bulk/interface distinction.

Important caveat: in M16 this came from a smooth Gaussian inclusion
representative, not from true material boundary terms. It is therefore real
derivative-supported evidence for a boundary-like response pattern, but still
a prototype rather than an actual computed material interface.

For Navier-Stokes, this suggests the first DRK regularity test:

```tex
\text{Does the } H_{qq}\text{ eigenvalue split control strain/vorticity
alignment before a concentration scale can blow up?}
```

The reason this matters is that the classical obstruction is not merely large
velocity; it is the alignment of vorticity with the stretching eigendirections
of the strain. A closure-curvature tensor with a forced core/shell eigenvalue
transition is a plausible DRK place to seek a sign, barrier, or anisotropic
susceptibility bound.

### 2. Phase-Radial Mixed Response Control

The generalized-forces hierarchy points to a nonstandard control location: the
unmapped phase-radial mixed blocks

```tex
H_{A Theta},\qquad
T_{q A Theta},\qquad
T_{u A Theta},\qquad
T_{A Theta Theta}.
```

These are not ordinary classical force terms. In the force paper they arise
from the same exact derivative hierarchy as standard mechanics and field
response, but they have no accepted direct classical equation. That is exactly
where the Navier-Stokes route should look for missing control.

The working hypothesis is:

```tex
\text{vortex stretching is the fluid-sector shadow of a phase-radial
mixed response block.}
```

More concretely, the dangerous strain-vorticity interaction should be tested
against the DRK blocks:

```tex
H_{u Theta},\quad H_{A Theta},\quad
T_{u A Theta},\quad T_{A Theta Theta}.
```

The aim is not to add these as new terms to standard Navier-Stokes. The aim is
to prove that exact closure imposes an identity, sign, monotonicity, or
dominance constraint on the first-correction Navier-Stokes sector that is
invisible after ordinary PDE projection.

## Thermodynamic Candidate Control

The thermodynamics paper supplies a second possible ingredient: exact
admissible evolution preserves normalization and increases entropy under
doubly stochastic evolution. For Navier-Stokes this suggests looking for an
exact-normalized fluid-sector entropy

```tex
S_DRK[u] := - \int rho_u \log rho_u \, d\mu_*
```

or contrast free energy

```tex
F_DRK[u] := E_DRK[u] - beta^{-1} S_DRK[u]
```

where `rho_u` is the density on exact closure states induced by the
fluid-sector observable. A useful theorem would say that `S_DRK` or `F_DRK`
controls a continuation-critical norm or prevents concentration of vorticity.

The thermodynamic route has to be exact-normalized. A generic entropy bound is
not enough; the functional must be inherited from the same `K`, `Phi_hat`,
`Theta`, and exact measure `mu_*` selected by the Fixed Point Law.

The Lean assembly target is:

```tex
ExactThermodynamicConcentrationChannelAudit
ExactThermodynamicBridgeDownstreamUseAudit
ExactFluidThermodynamicControlReduction
ExactThermodynamicClayReadinessAudit
exactFluidThermodynamicControlCertificateOfReduction
```

This reduction requires functional inheritance, monotonicity, concentration
control, a concentration-channel audit, and scale dominance to use the same
exact-normalized fluid control. The audit identifies the fluid-sector
concentration channel that actually feeds the continuation-critical quantity,
so subcritical entropy estimates, coarse-grained concentration measures, or
qualitative relaxation statements cannot substitute for the needed theorem. It
also ties scale dominance to the thermodynamics-across-scales source intake and
keeps the concentration-control theorem separate from the shell-core dominance
template.  The added `ExactThermodynamicCriticalChannelCoverageAudit` requires
that this finite-interval concentration theorem control the same selected
BKM-or-equivalent channel used by the global estimate, not a subcritical,
averaged, or auxiliary proxy. The Clay-facing readiness audit exposes that
this same exact thermodynamic channel is finite before continuation, feeds and
covers the selected continuation-critical quantity, is non-circular with the
global estimate, and does not replace the exact law by a coarse-grained or
averaged entropy.

The bridge-facing thermodynamic audit now adds one more ordering condition:
`ExactThermodynamicBridgeDownstreamUseAudit` requires the concentration
channel and its selected critical-channel coverage to be used only after the
closed standard bridge, official-data coverage, and no-modified-equation gates
are available.  Bridge readiness is therefore not allowed to masquerade as the
thermodynamic concentration theorem.

The open-obligation ledger records the same boundary for the thermodynamic
pillar: functional inheritance, exact monotonicity, scale dominance or its
across-scales adapter, the concentration-channel audit, channel-separation
audit, critical-channel coverage, proof queue, readiness audit, and bridge
handoff do not themselves prove the finite-interval fluid-sector concentration
theorem.  The concentration route closes only when
`ExactThermodynamicConcentrationControl` is assembled through
`ExactFluidThermodynamicControlReduction` and then into
`ExactFluidThermodynamicControlCertificate`.

## Scale Candidate Control

The across-scales paper supports the methodological rule already used in the
Navier-Stokes draft:

```tex
\text{different regimes are dominant balances inside one exact law.}
```

For regularity, the scale question becomes:

```tex
\text{Can a vorticity-concentrating scale remain a valid
Navier-Stokes first-correction dominant balance?}
```

The desired theorem would show that as a concentration scale approaches a
critical regime, either:

- exact DRK higher-order terms become dominant before singularity formation,
- the phase-radial mixed response cancels the stretching channel,
- or exact-normalized entropy/free energy forbids the concentration profile.

## Theorem Needed To Close The Clay Route

A DRK Clay-level proof would follow from a theorem of the following form.

```tex
\begin{theorem}[DRK continuation control, target]
Let u be the periodic incompressible fluid-sector projection of an exact
DRK trajectory. Suppose u satisfies the first-correction projected
Navier-Stokes law on [0,T). Then the exact closure response hierarchy
and exact-normalized thermodynamic evolution imply

    \int_0^T ||curl u(t)||_{L^\infty}\,dt < \infty

or an equivalent continuation-critical bound.
\end{theorem}
```

By the standard continuation criterion, such a theorem would rule out finite
time blowup for smooth periodic data. The hard part is to prove the hypothesis
that every smooth periodic divergence-free datum is realized by an exact DRK
fluid-sector trajectory without hidden restrictions.

The theorem now has two explicit internal certificates in the project:

- `HqqProjectedStretchingInequality`: the local bridge certificate that must
  convert the M16 `H_qq` core/shell signal into a projected stretching bound;
- `ForcesLocalPointwiseIdentityProofQueue`: the ordered local queue that must
  identify projected pairing, mixed residual, flux divergence, damping-sign
  penalty, and pointwise equality before projected assembly or global use;
- `DRKHierarchyControl`: the exact higher-order hierarchy certificate that
  must show all terms beyond the Navier-Stokes truncation are inherited from
  exact closure and controlled in a continuation-critical regime.

Neither certificate is proved yet. They are deliberately recorded as formal
interfaces so that the paper cannot silently treat the M16 observation, entropy
monotonicity, or scale dominance as a substitute for the Clay-level estimate.
The ordered pointwise queue is also not a substitute for the stretching theorem:
it is a proof-order guard that must be discharged before the completed
projected/integrated `H_qq` estimate is used globally.

## Near-Term Manuscript Tasks

1. Add a section identifying vortex stretching as the exact Clay obstruction.
2. Add a DRK response-hierarchy section importing `q`, `u`, `A`, `Theta`,
   `R_a`, `H_ab`, and `T_abc` from the force paper.
3. Develop the `H_qq` to strain bridge test in
   `notes/hqq-strain-bridge.md`: compare closure-Hessian eigenframes to strain
   eigenframes and vorticity alignment.
4. State a testable conjecture that residual stretching is controlled by
   `H_{A Theta}` / `T_{u A Theta}` / `T_{A Theta Theta}`.
5. Add an exact-normalized entropy/free-energy candidate from the
   thermodynamics paper.
6. State the DRK continuation-control theorem as the central open target.

This keeps the paper honest while making the path unmistakably DRK-first.
