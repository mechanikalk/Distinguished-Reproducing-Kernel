# M16 H_qq Closure-Layer Observation

Status: source observation for the Navier-Stokes dominant-balance route.

This note records the basic-closure simulation diagnosis that should be kept
attached to the `H_qq` route.  The visually nontrivial core/shell response in
M16 came from the second configuration response tensor

```text
H_qq = d^2 T_cell / d q d q,
```

rendered as the primary and secondary eigen-axes in the closure-layer plot.
It was not the first response `R_q`, nor the mixed/scalar response blocks
`H_qTheta` or `H_ThetaTheta`; those behaved as simpler vector or scalar
channels.

## Gaussian Representative

M16 used a smooth radial inclusion weight

```text
W(q) = exp(-||q - c||^2 / rho^2).
```

The local closure density produced

```text
H_qq = (1/2) area_cell k_q psi^2 Hess(W).
```

For this Gaussian radial weight,

```text
Hess(W) = W (4 r r^T / rho^4 - 2 I / rho^2).
```

The Hessian has two natural eigendirections:

```text
radial direction
tangential / orthogonal direction
```

Near the center, both directions are dominated by the negative isotropic term
`-2I/rho^2`, so the response is bulk-like.  Farther out, the rank-one radial
term `4 r r^T / rho^4` can flip the radial eigenvalue while the tangential
eigenvalue remains negative.  Thus the tensor changes character:

```text
core: mostly isotropic contraction / bulk curvature
shell: radial and tangential eigen-directions split
outer region: saddle-like radial-vs-orthogonal behavior
```

## Directed Representative

In the accelerating or directed variant, the weight was

```text
W(q) = exp(-||q-c||^2/rho^2 + beta <u, q-c>/rho).
```

Writing the exponent as `E`, one obtains

```text
Hess(W) = W (gradE gradE^T - 2I/rho^2).
```

The positive rank-one `gradE gradE^T` term makes the shell anisotropic and
biases the eigen-axis switch along the prescribed direction.

## Interpretation

The `H_qq` layer is showing curvature or susceptibility of the closure
density, not a flow field.  The shell appears where the second spatial
response changes sign or orientation, which makes it look like a
bulk/interface distinction.

The caveat is essential: in M16 this came from a smooth Gaussian inclusion
representative, not from true material boundary terms.  It is real
derivative-supported evidence for a boundary-like response pattern, but it is
still a prototype.  The Navier-Stokes paper may use it to seed the
`H_qq` eigenframe target and the forces-local pointwise identity search; it
must not use it as a material-boundary theorem, a flow-field computation, a
completed `H_qq`-to-strain bridge, or a Clay-facing continuation estimate.

## Project Hooks

- Manuscript: `tex/main.tex`, Remark `M16 Gaussian core/shell observation`.
- Lean interface: `M16HqqPrototypeEvidence`,
  `HqqGaussianPrototypeUseAudit`, `DirectedGaussianAnisotropicSignSplit`.
- Lean extractors: `primarySecondaryEigenAxesRenderedOfM16Evidence`,
  `smoothGaussianInclusionRepresentativeOfM16Evidence`,
  `radialTangentialEigenDirectionsOfM16Evidence`, and
  `directedVariantBiasesEigenAxisSwitchOfM16Evidence`.
- Route usage: `HqqNextAnalyticTarget`,
  `HqqPrototypeForcesCompatibilityAudit`, and the forces-local pointwise
  equality queue.
- Current guardrail: `ForcesLocalPointwiseCertificateProductionAudit` and the
  downstream `pointwiseCertificateProductionBeforeGlobalUse` gates keep the
  M16 Hessian evidence upstream of the actual forces-local certificate
  production path; the Gaussian core/shell pattern can seed the eigenframe
  target but cannot supply the completed pointwise certificate.
