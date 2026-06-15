# Navier-Stokes Dominant-Balance Review

The manuscript should remain a DRK-first Navier--Stokes paper, not a
standard-PDE-only proof attempt. Its stable contribution is still the
form-selection theorem spine:

1. import exact DRK phase/contrast structure;
2. define an incompressible fluid-sector chart;
3. classify the leading admissible first-order quadratic transport term;
4. recover incompressible Euler as the leading projected balance;
5. classify the first stable isotropic second-order correction;
6. recover incompressible Navier--Stokes as the first nontrivial local
   dominant-balance truncation.

The project has now selected the periodic Clay target on `T^3`, added the
standard PDE theorem package and DRK bridge interfaces, and separated the
positive regularity route from the official breakdown alternative. It also
records source integration from *A Sectoral Response Calculus for Exact Closure*, the fixed-point
bridge route, the thermodynamic monotonicity/concentration layer, and the
hierarchy/global-estimate audits.

## Current DRK Route

The best positive route is the forces-local `H_qq` route. The M16 simulations
identify the active layer as the second configuration response tensor
`H_qq = d^2 T_cell / d q d q`, not `R_q`, `H_qTheta`, or `H_ThetaTheta`.
For the Gaussian representative, `Hess(W)` naturally produces the core/shell
radial-versus-tangential eigenframe split; the directed variant biases the
same eigen-axis switch. This is real derivative-supported evidence for a
closure-curvature susceptibility channel, but it is still prototype evidence,
not a material-boundary theorem.

The Lean interface now forces that observation through an ordered proof queue:
`ForcesLocalPointwiseIdentityProofTarget`,
`ForcesLocalPointwiseIdentityProofQueue`,
`HqqFirstAnalyticReduction.pointwiseIdentityGate`, and
`HqqFirstAnalyticReduction.pointwiseIdentityQueueGate`. The queue orders the
local proof as projected pairing, mixed residual, flux divergence, penalty
sign, and pointwise equality before periodic integration or global use.
The newer certificate boundary is stricter: the generalized-forces
`ForcesLocalPointwiseIdentitySourceTheorem` and
`ForcesLocalPointwiseIdentitySourceProofQueue` are source-side inputs only.
They do not replace the completed Navier-Stokes
`ForcesLocalPointwiseIdentityCertificate`, whose `pointwiseEqualityProved`
field is the first place where the local equality can be counted downstream.

The bridge side has likewise been tightened. The global estimate, positive
route, completion reduction, and completion construction now preserve the
source-preserving closed-bridge handoff, so a route cannot keep only a generic
closed-bridge proposition while dropping the fixed-point theorem anchor,
phase/contrast observable, canonical normalization, exact-equation
no-leakage, Euler-cancellation, non-projective no-source, or admissible
Laplacian form-selection gates.

## Main Gaps

The decisive missing pieces are now sharper than the original checklist:

- construct the closed `DRKBridgeClosureCertificate` from the fixed-point
  paper into the standard periodic Navier--Stokes theorem package, preserving
  the source gates through the global estimate and final completion boundary;
- prove the forces-local `H_qq` pointwise identity and ordered queue, then the
  projected/integrated `H_qq` stretching estimate, without treating the source
  theorem target or source proof queue as the completed pointwise certificate;
- prove exact thermodynamic concentration control from the thermodynamics
  papers, without inserting a continuation-critical norm;
- prove exact hierarchy expansion/dominance and residual control on every
  finite interval;
- complete either the positive global a priori bound closing the Clay
  continuation criterion or the official breakdown construction.

## Integration Recommendation

Keep the paper DRK-first. The forces paper is the likely source of the missing
stretching identity through `H_qq` and phase-radial mixed blocks. The
fixed-point paper should supply the bridge/conjugacy construction. The two
thermodynamics papers should supply normalized concentration and monotonicity
control. The current queue and audit layer is useful because it prevents proxy
completion, but it is not itself a proof of regularity. The most productive
next theorem-sized target remains the forces-local residual-minus-penalty-plus
flux identity in one local chart, because it is the first place where the M16
`H_qq` core/shell evidence can become a genuine stretching estimate rather
than an eigenframe heuristic.
