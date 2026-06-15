# Companion Integration Audit

This audit records how the three companion papers are integrated into the
unified FPL manuscript and where their formal analogues live in Lean.

The integration is section-by-section rather than appended.  Companion
motivation, status remarks, consequences, and discussion prose are rephrased
into the appropriate local, boundary, and global tracks, while every displayed
definition, lemma, proposition, theorem, corollary, recurrence, and asymptotic
from the companion PDFs has a corresponding displayed statement in the unified
manuscript.  The companion PDFs remain in their paper folders as archival
source text for exact comparison.

## Scalar-Obstruction Rigidity

| Companion section | Unified manuscript analogue | Lean analogue |
| --- | --- | --- |
| Abstract | Scalar-obstruction opening paragraphs | `Drk.Papers.ScalarObstructionRigidity` module doc |
| 1 Motivation | Local Perturbative Rigidity; Consequence for the Fixed Point Law | scalar-only obstruction packages in `Basic`, reproduction primitives in `Common.Reproduction` |
| 2 Background family and perturbation class | Background Family and Perturbation Class | `BergmanBranchDimensionData`, perturbative witness structures |
| Remark 1 | Perturbative status remark | theorem-interface approach in `ScalarObstructionRigidity.lean` |
| 3 First variation of closure ratio | First Variation of the Closure Ratio | `NonconstantFirstVariationData` and related first-variation packages |
| 4 Monomial perturbations and radial trace term | Monomial Perturbations and the Trace Term | `RadialTraceBoundaryData`, `RadialTraceBoundaryAsymptotic` |
| Proposition 2 | Trace boundary behavior | `RadialTraceTerm.leadingCoefficient_ne_zero` |
| 5 Cutoff moments | Cutoff Moments | `CutoffMomentData`, `SphericalAverage.lean` |
| Lemma 3 | Cutoff moment ratio | finite and measure-facing spherical-average infrastructure |
| 6 One-parameter orbit calculation | One-Parameter Orbit Calculation | mixed-coefficient witness structures |
| Propositions 4 and 5 | Higher monomial modes; Linear mode | nonzero mixed coefficient witnesses |
| Theorem 6 | Monomial scalar-obstruction rigidity | monomial local-rigidity API |
| 7 General holomorphic perturbations | General Holomorphic Perturbations | local scalar-rigidity package |
| Corollary 7 | Local scalar-obstruction rigidity | exported local scalar-obstruction rigidity theorem route |
| 8 Consequence for FPL | Consequence for the Fixed Point Law | FPL selection hypotheses import the local scalar-rigidity package |
| 9 Discussion | Local Discussion | explicitly recorded as a local, not global, rigidity result |

## Boundary Scalar-Obstruction Rigidity

| Companion section | Unified manuscript analogue | Lean analogue |
| --- | --- | --- |
| Abstract | Boundary Contact Rigidity; Boundary Discussion | `Drk.Papers.BoundaryScalarObstruction` module doc |
| 1 Motivation | Boundary Contact Rigidity | `BoundaryContactResidue`, scalar/radial boundary data |
| 2 Invariant kernel class and boundary factorization | Invariant Kernel Class and Boundary Factorization | `Factorization.lean`, `PowerLaw.lean` |
| Remark 1 | Meaning of the boundary factorization | boundary power-law and deformation-factor structures |
| 3 Boundary scalar obstruction | Purely Scalar Boundary Obstruction | `BoundaryContactResidue.IsScalar`, `StandardContactVolumeData` |
| Definition 2 | Purely scalar boundary obstruction | `BoundaryAngularData.IsRadial` |
| 4 Off-diagonal deformation factor | The Off-Diagonal Deformation Factor | `OffDiagonalBoundaryFactorFormula` |
| Lemma 3 | Off-diagonal rigidity of the deformation factor | `TwoAxisFrame`, non-radial witness constructors |
| 5 Radial versus angular boundary data | Radial Versus Angular Boundary Data | `NonRadialWitness.not_radial`, contact-residue wrappers |
| Lemma 4 | Radial factors preserve scalar contact residue | radial/non-radial angular data interface |
| 6 Boundary scalar-obstruction rigidity | Boundary Scalar-Obstruction Rigidity | boundary rigidity API in `BoundaryScalarObstruction.lean` |
| Theorem 5 | Boundary scalar-obstruction rigidity theorem | deformation-constant and no-nonradial-residue routes |
| Corollary 6 | Boundary selection of the Bergman power-law class | `PowerLaw.lean` selection package |
| 7 Discussion | Boundary Discussion | recorded as boundary, not global, class selection |

## Global Bergman Rigidity

| Companion section | Unified manuscript analogue | Lean analogue |
| --- | --- | --- |
| Abstract | Global Rigidity Layer; Global Motivation and Status | `Drk.Papers.GlobalBergmanRigidity` module doc |
| 1 Motivation | Global Motivation and Status | global-rigidity theorem-interface layer |
| 2 Invariant kernel class and radial weight | Invariant Kernel Class and Radial Weight | `BergmanPowerLawData`, `GlobalBergmanPowerLaw` |
| 3 Global radial-weight rigidity | Global radial-weight rigidity theorem | radial-weight-to-power-law interface |
| Theorem 1 | Global radial-weight rigidity | `GlobalBergmanPowerLaw` package used downstream |
| Remark 2 | Remark after radial-weight theorem | global problem reduction statement |
| 4 Taylor-path induction program | Taylor-Path Induction | Taylor-path induction data in `Basic.lean` |
| Lemma 3 | Convolution-size estimate | coefficient-scale interface |
| Lemma 4 | Order-\(J\) coefficient correction changes boundary factor | boundary deformation interface |
| Lemma 5 | Order-\(J\) radial correction forces coefficient correction | Taylor forcing input |
| Theorem 6 | Taylor-path induction scheme for global Bergman rigidity | contradiction against boundary scalarity |
| Remark 7 | Final conditional global-rigidity remark | explicitly conditional global package |

## Figure

The FPL dependency map is restored as the original arrow diagram rather than a
replacement table.  It preserves the original node layout, dependency labels,
track colors, and intended references, with the purposeful update that the
primitive node now uses the pair-valued exact-closure law
`T_K(Sigma) = (K, Sigma')`, `K subsetneq Sigma'`.
