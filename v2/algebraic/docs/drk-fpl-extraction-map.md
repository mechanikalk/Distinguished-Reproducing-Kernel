# DRK/FPL Extraction Map

This note replaces the older dependency framing.  The algebraic `CH2`
calculus is not imported from DRK or FPL.  Those papers may tell us which
patterns are interesting, but every such pattern must be rebuilt here as
ordinary complex-hyperbolic geometry before it can be used in an application.

Reference tree:

```text
/Users/socrates/projects/physics/fpl
```

Active project:

```text
/Users/socrates/projects/physics/algebraic
```

## Extraction Rule

```text
external cue -> intrinsic CH2 object -> checked identity/proposition -> optional application
```

No selected branch, response sector, source certificate, residue package, or
physical interpretation is a premise of a core theorem.  If a useful idea is
found in the external corpus, the immediate deliverable is a Hermitian,
projective, CR/contact, kernel, or finite-incidence statement in this project.

## 1. Preferred Branch Cue

External cue:

```text
a distinguished normalized CH2 realization is useful
```

Independent object developed here:

```text
CH2 = P(V_-),    partial CH2 = P(V_0)
```

with negative, null, and positive projective strata defined from a Hermitian
form of signature `(2,1)`.

Core targets:

```text
ProjectiveHermitianForm
ProjectivePoint
NegativeProjectivePoint
NullProjectivePoint
PositiveProjectivePoint
```

Application use, later:

```text
an external selected branch may instantiate this already-defined CH2 model
```

## 2. Hermitian Kernel Cue

External cue:

```text
Hermitian kernels and diagonal positivity organize normalized overlap data
```

Independent object developed here:

```text
B(z,w) = 1 - <z,w>
K_gamma(z,w) = B(z,w)^(-gamma)
B(z,w)/B(z,z)
```

The normalized-ball kernel is a CH2 theorem in the ball chart, not an imported
kernel package.

Core targets:

```text
CH2Core.NormalizedBallKernelCore
CH2Core.NormalizedBallKernelCore.powerLawKernel
CH2Core.NormalizedBallKernelCore.leftNormalizedBaseRatio
CH2Core.NormalizedBallKernelCore.leftNormalizedPowerRatio
CH2Core.complexEuclideanTwoBallKernelCore
```

## 3. Phase/Contrast Cue

External cue:

```text
normalized overlap splits into phase and contrast data
```

Independent object developed here:

```text
B(z,w)/B(z,z)
  =
unit(B(z,w)) * (|B(z,w)| / (1 - ||z||^2))
```

This is just the left-normalized Hermitian pair-base factorization.  Any
application phase/contrast names are readouts from this identity.

Core targets:

```text
CH2Core.NormalizedBallKernelCore.LeftNormalizedFactorizationCore
CH2Core.complexEuclideanTwoBallBaseRatio_factorization
CH2Core.complexEuclideanTwoBallNaturalFactorizationCore
```

## 4. Boundary Residue Cue

External cue:

```text
boundary residues and boundary angular carriers are important
```

Independent object developed here:

```text
partial CH2 = P(V_0)
```

with the standard Heisenberg chart, null lift, CR/contact form, and contact
volume density:

```text
theta = dt + 2(x dy - y dx)
theta wedge dtheta = 4 dt wedge dx wedge dy
```

Core targets:

```text
CH2Core.standardHeisenbergLift_null
CH2Core.standardFiniteHeisenbergPairKernel
CH2Core.standardFiniteHeisenbergContactForm
CH2Core.standardFiniteHeisenbergContactForm_wedge_dtheta_coeff
CH2Core.standardHeisenbergContactVolumeDensityCandidate
```

## 5. Boundary Chart Cue

External cue:

```text
a selected boundary chart should control compactified boundary data
```

Independent object developed here:

```text
Heisenberg boundary = C x R plus infinity
```

with boundary pairing, cross-ratio, triple product, compactified similarities,
and the standard inversion induced by the Siegel coordinate swap.

Core targets:

```text
CH2Core.standardHeisenbergBoundaryCrossRatio
CH2Core.standardHeisenbergBoundaryTripleProduct
CH2Core.CompactifiedHeisenbergContactConformalMap
CH2Core.CompactifiedHeisenbergContactChartTransition
CH2Core.standardFiniteHeisenbergInversion_projectivelyEquivalent_siegelSwap
```

## 6. Closure Or Zero-Distance Cue

External cue:

```text
two points can force a boundary/null closure witness
```

Independent object developed here:

```text
v(z,w) = h(z,z) w - h(w,z) z
h(v(z,w),v(z,w)) = h(z,z) Delta_H(z,w)
```

Zero Hermitian quadrance gives a projective null-join witness when the
non-null points are projectively distinct.

Core targets:

```text
CH2Core.HermitianJoinForm.joinNullWitness_self
CH2Core.HermitianJoinForm.nullJoinProjectivePointOfQuadranceEqZeroDistinct
CH2Core.standardSiegelJoinNullWitness_null_of_gramDet2_eq_zero
```

## 7. Finite Carrier Cue

External cue:

```text
finite closure data suggest finite unitary and incidence structures
```

Independent object developed here:

```text
finite Hermitian projective geometry over fields with involution
```

The core finite model is a Hermitian unital/incidence problem: null boundary
points, positive-pole chains, scalar norm fibers, signed base norm-value
equations, support profiles, quotient-level incidence realizations, and
incidence double-counting.

Core targets:

```text
ProjectiveHermitianFormOver.FiniteHermitianNormFiberWitness
ProjectiveHermitianFormOver.FiniteHermitianSignedNormEquationWitness
ProjectiveHermitianFormOver.FiniteHermitianUnitalSupportProfile
ProjectiveHermitianFormOver.finiteHermitianUnitalSupportProfileOfFiniteFieldNormRankTwo
ProjectiveHermitianFormOver.FiniteHermitianPositivePoleUnitalRealization
ProjectiveHermitianFormOver.RankTwoFiniteFieldPositivePoleUnitalRealizationTarget
```

## 8. Response-Channel Cue

External cue:

```text
application language names response channels for pair, phase, contact, and kernel data
```

Independent object to use in the core:

```text
readout maps from already-defined CH2 invariants
```

The direction is always outward: pair invariants, triple products,
cross-ratios, contact densities, and kernel ratios may be read into later
application labels, but those labels do not define the invariants.

Core target:

```text
CH2Core.CH2InvariantReadoutCore
CH2Core.UniversalHermitianProjectiveCalculusCore
```

## 9. Source-Package Cue

External cue:

```text
a later theorem wants one package containing boundary, contact, phase, and kernel data
```

Independent object to use in the core:

```text
Universal Hermitian projective calculus package
```

This is not a source theorem imported from another program.  It is a
CH2-native bundle whose fields are already-defined boundary pairings, triple
products, cross-ratios, contact-density readouts, normalized-ball kernel
ratios, and the left-normalized phase/contrast factorization.

Core targets:

```text
CH2Core.UniversalHermitianProjectiveCalculusCore
CH2Core.UniversalHermitianProjectiveCalculusCore.readout_kernelRatio_eq_phase_contrast
CH2Core.complexEuclideanTwoBallUniversalCalculusCore
```

## 10. Finite Row/Line Cue

External cue:

```text
finite closure data suggest rows, columns, and a unique common chain
```

Independent object to use in the core:

```text
Hermitian unital incidence for null projective points and positive polar lines
```

The remaining general finite-field theorem should be phrased as two intrinsic
coordinate tasks: construct projective charts of size `q+1` for orthogonal
null rows, and prove scalar-line uniqueness for the common positive pole
orthogonal to two nonprojectively equivalent null representatives.

Core targets:

```text
ProjectiveHermitianFormOver.HermitianOrthogonalRowProjectiveChartCertificate
ProjectiveHermitianFormOver.OrthogonalUniquePoleLineCertificate
ProjectiveHermitianFormOver.RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute
```

## 11. Application Bridges

The following files are allowed to mention selected branches, source
certificates, response gates, or application-specific names because they are
downstream bridges:

```text
formalization/Stage4FPLBoundaryBridge.lean
formalization/Stage5SourceTheoremTarget.lean
formalization/Stage6SourceCertificatePacket.lean
```

They should be read as:

```text
already-developed CH2 calculus -> external application theorem
```

never as:

```text
external application theorem -> definition of CH2 calculus
```

## Current Review Gate

The core path remains:

```text
formalization/Stage1RawHermitianAlgebra.lean
formalization/Stage2ProjectiveQuotient.lean
formalization/Stage3InvolutivePhaseQuotient.lean
formalization/Stage4CH2BoundaryKernelCore.lean
```

These files should continue to scan clean for DRK/FPL application vocabulary.
When a new useful cue is found in the external tree, add an entry to this map
and a CH2-native definition, proposition, or Lean target before adding any
bridge theorem.
