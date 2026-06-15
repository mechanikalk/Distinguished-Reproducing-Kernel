# DRK Source Priority Map

This note records the current reading order for the DRK-first Navier-Stokes
paper.  The purpose is to keep each upstream paper in the role it can actually
support, especially after the M16 `H_qq` diagnosis.

## Priority Order

1. **Fixed Point Law / No Free Parameters**

   This is the initial closure source.  It supplies exact non-projective
   closure, the pair-valued output `T_K(Sigma) = (K, Sigma')`, strict
   containment `K subsetneq Sigma'`, phase/contrast data, selected branch, and
   canonical normalization.  The Navier-Stokes bridge must start here.  A
   purely classical, non-DRK, projective, or coarse-grained initial route is
   not the route being pursued.

2. **A Sectoral Response Calculus for Exact Closure**

   This is the primary source for the local `H_qq` pointwise theorem.  The
   sectoral response calculus TeX now states this as the Navier-Stokes local
   `H_qq` source target, matching the Lean intake objects.  The
   missing identity is a response-hierarchy statement:

   ```text
   projected vorticity-strain pairing
   =
   exact mixed phase-radial residual
   - projected H_qq damping penalty
   + pre-integration divergence flux.
   ```

   The force paper is where the second configuration Hessian, the mixed
   phase-radial residual, the minus-penalty convention, and the divergence
   flux have to be proved before projection into the Navier-Stokes chart.

3. **Thermodynamics**

   This is the downstream finite-interval control source.  It should help
   bound the selected residual or continuation-critical channel after the
   local forces identity, source-to-fluid transfer, bridge closure, and
   channel separation have been fixed.  It cannot replace `H_qq`, provide the
   local damping sign, or serve as the forces-local equality theorem.

4. **Thermodynamics Across Scales**

   This supplies the dominant-balance template: shell/core or local Gaussian
   regimes can guide the critical-channel selection, but they do not by
   themselves prove a material-boundary theorem or a Navier-Stokes regularity
   estimate.

5. **M16 Basic Closure Simulations**

   The observed core/shell pattern came from the second configuration response
   tensor

   ```text
   H_qq = d^2 T_cell / dq dq.
   ```

   It was not `R_q`, `H_qTheta`, or `H_ThetaTheta`.  For the smooth Gaussian
   representative

   ```text
   W(q) = exp(-||q-c||^2 / rho^2)
   Hess(W) = W (4 r r^T / rho^4 - 2 I / rho^2),
   ```

   the radial eigenvalue flips while the tangential eigenvalues remain
   negative.  In the directed variant

   ```text
   W(q) = exp(-||q-c||^2/rho^2 + beta <u,q-c>/rho),
   Hess(W) = W (gradE gradE^T - 2 I/rho^2),
   ```

   the shell becomes anisotropic and the eigen-axis switch is biased along
   the prescribed direction.

   This is real derivative-supported eigenframe evidence, but it is not a
   flow field, not a material-boundary computation, not the bridge theorem,
   and not a global estimate.

## Immediate Consequence

The next theorem target is still the forces-local pointwise transfer:

```text
ForcesSourceToNavierStokesTransferSlotCertificates
-> ForcesSourceToNavierStokesEqualityProductionAudit
-> ForcesSourceToNavierStokesPointwiseTransfer
-> ForcesLocalPointwiseIdentityCertificate.
```

The source-extraction table is now mirrored in Lean by
`HqqUpstreamSourceExtractionAudit`, constructed from the source-priority map,
the FPL bridge source audit, the generalized-forces and thermodynamic import
packages, and the concrete
`ForcesSourceToNavierStokesTransferSlotCertificates`.  It now also carries
the generalized-forces source-production audit before the slot transfer, with
`sourceProductionAuditOfHqqUpstreamSourceExtractionAudit` exposing that
package.  Its no-proxy extractor
`noProxyGatesOfHqqUpstreamSourceExtractionAudit` keeps this as ordering and
provenance evidence rather than a completed pointwise theorem or projected
stretching theorem.

Only after that pointwise equality exists should thermodynamic concentration
and exact hierarchy control be allowed into the global estimate.

The Lean open-obligation ledger therefore treats this map as ordering
bookkeeping only.  It explicitly records that source priority does not prove
bridge closure, the forces-local `H_qq` pointwise identity, thermodynamic
concentration, or global regularity.
