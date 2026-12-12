# CH2-Independent Development Plan

The project is a CH2-native algebraic calculus.  Wildberger, DRK, and FPL are
motivation sources and later application contexts; they are not ingredients of
the core construction.

## Non-Negotiable Rule

```text
external cue -> CH2-native definition/proposition -> optional application
```

An external cue may be mentioned only as motivation.  The core must cite the
translated CH2 definition or proposition, proved here or explicitly listed as
an open CH2 target:

- Hermitian projective/null definition;
- pair, triple, cross-ratio, phase, or spread invariant;
- boundary CR/contact definition or theorem;
- normalized-ball kernel definition or theorem;
- finite Hermitian incidence, support, normal-form, or scalar-norm theorem.

No DRK/FPL selected branch, source packet, response sector, physical
interpretation, or theorem name may appear as a hypothesis in the core
calculus.

## Current Native Core

| External motivation | CH2 replacement now used |
| --- | --- |
| preferred boundary chart | standard Heisenberg null lift and compactified null boundary |
| contact residue | CR contact form and contact-volume density |
| selected kernel package | normalized ball kernel `K_gamma(z,w) = (1 - <z,w>)^(-gamma)` |
| phase/contrast overlap | left-normalized Hermitian pair-base factorization |
| response-channel labels | one-way readouts from pair, triple, cross-ratio, contact, and kernel invariants |
| finite carrier/count cue | finite Hermitian null-boundary and positive-pole incidence |
| finite row/line cue | scalar-plane Hermitian orthogonality row charts and determinant-pole normal forms |
| source-packet language | integrated CH2 calculus package plus separate application bridge |

## Lean Core Path

Core files:

```text
formalization/Stage1RawHermitianAlgebra.lean
formalization/Stage2ProjectiveQuotient.lean
formalization/Stage3InvolutivePhaseQuotient.lean
formalization/Stage4CH2BoundaryKernelCore.lean
```

These are the proof inputs for the CH2 paper.

Bridge files:

```text
formalization/Stage4FPLBoundaryBridge.lean
formalization/Stage5SourceTheoremTarget.lean
formalization/Stage6SourceCertificatePacket.lean
```

These files are downstream applications.  They may consume CH2 invariants; they
may not define them for the core.

## Paper Order

1. Hermitian projective/null model of `CH2`.
2. Pair invariant, determinant quadrance, and polar spread.
3. Triple product and Cartan phase class.
4. Hermitian cross-ratio identities.
5. Boundary CR/contact calculus in the Heisenberg chart.
6. Compactified chart transitions and standard inversion.
7. Normalized ball kernel and left-normalized factorization.
8. Integrated CH2 readout package.
9. Finite Hermitian/involution incidence outlook.
10. Short motivation/application note explaining the external origins without
    importing their theorem machinery.

## Completion Gate

The manuscript and core docs should pass this scan:

```sh
rg -n "FPL|DRK|selected|source theorem|response|Euler|Generalized|closure" tex/main.tex docs claims.md lean.md
```

Acceptable hits are limited to motivation, extraction-rule, bridge-separation,
and application sections.  Core theorem statements and proofs should use only
CH2 language.
