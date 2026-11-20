# Second-pass H/O dependency reduction

Scope: copied package only. The original research tree is unchanged.
No build was run by this subtask; root verification must validate the final
merged import closure and all 38 paper axiom-report roots.

The following reductions remove declaration blocks and replace transitive
research imports with direct prerequisites. Every retained declaration body
was kept verbatim by slicing the copied source; no theorem statement, proof,
or definition body was rewritten.

| Module | Original lines | Retained lines |
|---|---:|---:|
| `QuaternionicCompactNormCubic` | 352 | 184 |
| `QuaternionicCompactFrameRestriction` | 240 | 181 |
| `QuaternionicWeightedCubicAudit` | 264 | 42 |
| `QuaternionicCubicMeasureObstruction` | 118 | 13 |
| `OctonionicWeightedCubicMeasure` | 204 | 172 |
| `OctonionicBoundaryObstruction` | 328 | 38 |

## Cuts

- `QuaternionicCompactNormCubic`: removed the unused finite feature model,
  feature-contraction proof, unweighted convenience wrapper, and normalized/
  gauged variants. Retained the full four-probe weighted contradiction and
  every identity it uses. Replaced the evaluation-model import with the
  smaller `QuaternionicWeightedCubicAudit` plus direct integral/tactic imports.
- `QuaternionicCompactFrameRestriction`: removed the unreferenced
  `ambient_product_reduction` convenience identity and the gauged-kernel
  extension. Retained the ambient-coordinate reduction and
  `no_ambient_reproduction` used by `QuaternionicCandidateRuleExclusion`.
- `QuaternionicWeightedCubicAudit`: retained only `kernel`, its two origin
  identities, `diagonal`, and `averaged_section`. Removed the separate overlap,
  covariance, derivative, complex-slice, and affine-measure audit branches.
- `QuaternionicCubicMeasureObstruction`: retained the original half-radius
  `marker` under the same namespace. Its separate real-valued candidate and
  measure-exclusion path are not used by the paper's homogeneous quaternionic
  contradiction.
- `OctonionicWeightedCubicMeasure`: removed the quaternion-slice comparison,
  unused probe-domain convenience theorem, and unused right-unit helper.
  The full eight-coordinate integral contradiction is unchanged. Directly
  imports the Fano-coordinate product instead of quaternionic/positivity
  side branches.
- `OctonionicBoundaryObstruction`: retained `Vertical`, `Horizontal`, `gram`,
  `cross`, `octMul`, and `octConj` exactly. Removed the independent boundary
  bracket/isotropy/no-invariant-line development, which is not used by the
  retained positive-measure contradiction.

Before edits, module-import simulation of these cuts freed 14 modules and
2,160 source lines in addition to the declaration reductions above:
`CanonicalKernelPairMetric`, `CompactKernelTransportNormalization`,
`CubicTransitionNoExtension`, `OctonionicCircleContraction`,
`OctonionicCompactPhaseAudit`, `OctonionicCubicPositivity`,
`OctonionicInverterSquare`, `QuaternionicCircleContraction`,
`QuaternionicCubicMetricAudit`, `QuaternionicCubicPositivity`,
`QuaternionicEvaluationPair`, `QuaternionicInverterSquare`,
`QuaternionicRadialGaugeAudit`, `QuaternionicWeightedCubicEvaluation`.

These files were not deleted by this subtask. The root reduction pass must
recompute the shared import closure after all parallel edits and remove only
files no longer reachable. Direct Mathlib import sufficiency is pending the
merged build.
