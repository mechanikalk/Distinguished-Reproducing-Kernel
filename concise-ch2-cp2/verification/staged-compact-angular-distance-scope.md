# Frozen scratch angular metric on compact projective rays

The draft `CompactAngularDistanceDraft` works with the actual quotient `Projectivization ℂ (Fin 3 → ℂ)`, the positive compact signed Hermitian pairing, and the actual projectivization of a pole's orthogonal kernel. It constructs the distance `arccos (sqrt overlap)`, proves the triangle inequality and separation, packages a `MetricSpace`, and proves an attained point-to-polar-line `Metric.infDist` formula including zero projection.

The construction assumes neither a metric law for the kernel readout nor the desired point-to-line distance identity. The triangle proof aligns representatives by actual unit complex phases and applies Mathlib's real inner-product angle triangle inequality. Separation uses the complex Cauchy–Schwarz equality case and equality of represented projective rays. A separate theorem realizes the distance as the minimum of real angles over all unit complex phases.

`angular_infDist_attained` uses the local instance `angularMetric`: its infimum is an actual infimum in the metric constructed here. It combines the canonical module's attained overlap maximum with monotonicity of square root and antitonicity of arccos. The canonical maximum includes the zero-projection branch, with a nonempty polar projective line proved explicitly. No nonzero projection guard is added.

The exact final formula is `(pointLineSpread true x p).re = sin (Metric.infDist [x] (polarLine p)) ^ 2` for any nonzero representatives x and p. Compact positive definiteness derives all required self-pairing denominators. The polar-line optimum is stated directly for arbitrary actual projective rays, with no choice of affine chart or incidence axioms.

## Verification and provenance

The source and a verbatim-prefix audit compile with `-DwarningAsError=true`, Lean 4.29.1 and pinned Mathlib revision `5e932f97dd25535344f80f9dd8da3aab83df0fe6`. There are 28 public declarations and 23 source theorems. The independent public audit checks eight exact endpoint signatures and all 28 public axiom sets. A separate imported-module exporter audits every owned declaration, including private and generated declarations, and exports actual type/body dependencies for route checks. See the manifest for the exact final counts, hashes, and route results.

All additional compiled outputs live under `/private/tmp`. Eleven missing pinned Mathlib modules were compiled sequentially with one thread; the exact dependency build list and source hashes are preserved separately. No network, Lake invocation, source manuscript changes, or main cache writes were used for this scratch artifact.

## Exact source relationship and remaining boundary

CDI 4189–4210 states the compact Fubini–Study line-distance formula and signed noncompact residual readout. This draft proves the compact formula for a newly constructed angular metric and actual metric infimum. The canonical main module already provides the algebraic projection/overlap extremum; the signed noncompact residual and normalized retained norm are independent QuadranceSpread results.

This is not yet a proof identifying the angular metric with a separately constructed Riemannian Fubini–Study metric, its path-length distance, or minimizing geodesics. Pinned imports do not supply a synthesized `TopologicalSpace Ray` instance; `angularMetric` supplies its own metric topology. Equality with the natural explicitly coinduced projective quotient topology remains a separate theorem. No internal `ProofMember` certification is claimed. The whole CDI metric assertion must remain open at this checkpoint.

The manuscript's compact normalization is inconsistent or incompletely documented: CDI 300–310 uses `cos² d₊ = η₊`, and 4190–4195 uses the consistent line formula `sin² d_FS = s₊`; its table at 8439–8440 instead prints `2 arccos sqrt η₊`. The draft uses the undoubled arccos convention. For the doubled convention the line identity requires `sin²(d/2)`, so this difference cannot be hidden as a harmless notation change.

The separate Drk modules inspected do not close this boundary. `KernelGeometryCover.MetricFromKernel` takes the desired metric identification as an assumption; `CH2Distance` is a readout without a metric-space proof. `CanonicalKernelPairMetric` and `TwoEvaluationFiberMetric` concern normalized kernel overlaps, and `MetricReturn` concerns norm-preserving infinitesimal flow, not the compact project's Riemannian distance.

Independent read-only review by polynomial_semantics found no defect in phase alignment, separation, actual infimum attainment, or retention of the zero-projection case. The topology and Riemannian-identification boundaries above agree with that review.
