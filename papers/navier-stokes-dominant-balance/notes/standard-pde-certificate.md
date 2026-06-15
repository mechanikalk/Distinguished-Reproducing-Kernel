# Standard PDE Certificate

Purpose: isolate the classical Navier-Stokes theorem package that the DRK
estimate must plug into. This keeps the paper from treating standard PDE
continuation as an informal black box.

## Selected Setting

The manuscript uses the periodic global-regularity route:

```tex
\Omega = \mathbb T^3,\qquad \nu>0,\qquad f=0,
```

with smooth periodic divergence-free initial data and pressure normalized by

```tex
\int_{\mathbb T^3} p\,dx = 0.
```

## Certificate Components

1. **Solution class.** Work in `H^s_sigma(T^3)` for `s > 5/2`, with smooth
   data interpreted as lying in every such Sobolev class.

2. **Projected-pressure equivalence.** The projected equation

   ```tex
   \partial_t u + P((u\cdot\nabla)u)=\nu\Delta u
   ```

   must be equivalent to the pressure form in the chosen Clay benchmark.

3. **Pressure reconstruction.** The pressure is recovered in the mean-zero
   periodic gauge, usually through the Poisson constraint.

4. **Local theory.** Smooth periodic divergence-free data give a unique local
   strong solution with smooth persistence.

5. **Continuation criterion.** A continuation-critical quantity is fixed, for
   example a BKM-type vorticity quantity

   ```tex
   \int_0^T ||\omega(t)||_{L^\infty}\,dt.
   ```

   An equivalent high-Sobolev criterion is acceptable if it is stated
   precisely.

6. **Local-to-global implication.** A finite continuation-critical bound on
   every finite interval extends the local strong solution globally and
   preserves smoothness.

7. **Classical reference package.** The local strong theory, pressure recovery,
   smooth persistence, and BKM or equivalent continuation criterion must be
   cited from standard PDE literature, not inferred from DRK. The manuscript
   currently points to Temam, Constantin-Foias, Majda-Bertozzi, and
   Beale-Kato-Majda as the reference spine.

8. **Official Clay source audit.** The selected target must be tied to the
   Clay Mathematics Institute Millennium problem page and Fefferman official
   problem description.  The chosen branch is the periodic three-dimensional
   global-smoothness alternative with positive viscosity, smooth
   divergence-free periodic data, the paper's zero-forcing convention, and no
   switch to whole space, Euler, or a modified equation.

9. **Instantiation audit.** The cited theorem must be instantiated for the
   same selected PDE problem used by the DRK endpoint: periodic torus, zero
   forcing, positive viscosity, mean-zero pressure gauge, `H^s_sigma(T^3)`
   with the exponent threshold, smooth Clay data, and the same BKM or
   equivalent continuation-critical quantity.

10. **Target/PDE alignment audit.** Before any DRK global estimate is plugged
   in, the selected Clay target and the standard PDE reduction must be
   certified as the same problem: same torus, zero forcing, positive viscosity,
   smooth divergence-free data class, mean-zero pressure gauge, continuation
   channel, selected-target coverage, and no target switching.

## DRK Interface

The standard PDE certificate does not prove the DRK estimate. It only says what
the DRK estimate must deliver:

```tex
ContinuationCriticalBound
=> smooth global periodic solution.
```

The DRK side must then prove the bound using:

- `DRKBridgeClosureCertificate`;
- `HqqProjectedStretchingInequality`;
- `ExactNormalizedFluidThermodynamicControl`;
- `DRKHierarchyControl`;
- `DRKGlobalRegularityEstimateCertificate`.

## Current Formal Hooks

- `StandardPeriodicLocalWellPosedness`
- `StandardPeriodicContinuationCriterion`
- `BKMVorticityCriterion`
- `OfficialClayProblemStatementAudit`
- `StandardPeriodicPDEReferencePackage`
- `officialClayProblemStatementAuditOfReferencePackage`
- `StandardPeriodicPDEInstantiationAudit`
- `StandardPeriodicPDEAnalyticObligationSet`
- `standardPeriodicPDETheoremReductionOfAnalyticObligations`
- `StandardPeriodicPDETheoremReduction`
- `standardPeriodicPDETheoremCertificateOfReduction`
- `StandardPeriodicPDETheoremCertificate`
- `PeriodicClayTargetStandardPDEAudit`
- `periodicClayTargetStandardPDEAuditOfReduction`
- `instantiationAuditOfStandardPDECertificate`
- `StandardContinuationDRKHandoffAudit`
- `standardContinuationDRKHandoffAuditOfGlobalEstimate`
- `gatesOfStandardContinuationDRKHandoffAudit`
- `noProxyGatesOfStandardContinuationDRKHandoffAudit`
- `standardContinuationOpenAnalyticObligations`
- `DRKPeriodicClayPositiveRoute`

`StandardPeriodicPDEAnalyticObligationSet` is the classical-analysis proof
surface. It lowers to `StandardPeriodicPDETheoremReduction` only after the
periodic Sobolev local theory, projected/pressure equivalence, mean-zero
pressure reconstruction, BKM or equivalent continuation theorem, smooth
persistence, selected-target instantiation, and no-hidden-DRK-estimate gate are
present. The instantiation audit prevents using a nearby classical PDE theorem
with a different domain, forcing, pressure gauge, solution class, viscosity
convention, or continuation quantity.

`PeriodicClayTargetStandardPDEAudit` is the Clay-facing version of the same
guard. It is now carried by the positive-route reduction so the DRK estimate is
only read against the selected periodic target after the standard PDE reduction
has been matched to that target.

`StandardContinuationDRKHandoffAudit` is the final proof-order guard.  It
packages a completed global estimate together with the standard continuation
criterion and records that the finite DRK bound is available before standard
continuation is invoked, that the continuation criterion consumes that bound,
and that the global estimate, closed bridge, and standard PDE theorem use the
same BKM-or-equivalent continuation quantity.  Its no-proxy extractor and the
open-ledger fields record that local well-posedness, the BKM criterion, and the
handoff audit itself do not prove the finite DRK bound.
