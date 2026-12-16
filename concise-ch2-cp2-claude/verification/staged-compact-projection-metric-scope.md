# CDI compact projection distance — exact gap map and checked prerequisite

Scope: scratch only. No repository, ledger, checker, umbrella, or Lake artifact was changed. The new source `/private/tmp/CompactProjectionOptimality.lean` passed a warning-strict direct Lean 4.29.1 audit containing its verbatim source, six exact-signature queries, and all 18 declaration axiom queries (15 theorems, 3 definitions). All axiom sets are contained in `{propext, Classical.choice, Quot.sound}`. This is not a proof of the entire named source corollary.

## Source assertion and domains

Exact source ID: `CDI:signed-point-line-projection-residuals:corollary:compact-distance-and-noncompact-residual-readout`.
Source file: `algebraic/compact-dual-invariants/tex/main.tex`.
Statement: 4189–4210; proof: 4212–4237; spread definition: 4056–4070; projection definition: 4072–4079.

1. Compact clause4190–4195: `s_+([x],p⊥) = sin² d_FS([x], PH(p⊥))`. This requires a genuine global point-to-projective-line distance with the indicated Fubini–Study normalization and the minimization statement. It is not supplied by an algebraic residual identity.
2. Noncompact clause4196–4202: the same normalized quotient is the signed residual attached to the polar hyperplane. It makes no noncompact geodesic-distance or positivity assertion. Existing `Concise.QuadranceSpread.pointLineSpread_eq_pairEta` supplies the exact quotient equality.
3. Both-face clause4203–4209: `1 - s = Δ/(h(x,x)h(p,p))` is the normalized projected norm. Existing `quadrance_add_spread`, `quadrance_gram_formula`, and the definition `quadrance` supply this exact algebraic statement.

The inherited base guards are `h(x,x)≠0` and `h(p,p)≠0` (4056–4066). On the compact carrier these mean `x≠0,p≠0`. The preceding projection-quadrance proposition4143ff additionally requires the projection non-null/nonzero, because it takes its projective class. That extra guard must not silently be imposed on a claim of the global point-to-line formula. If the corollary is instead read as inheriting the narrower proposition's setup, explicitly record that restriction. The displayed global formula is mathematically valid when projection is zero, but needs a separate proof branch; source4218–4219 only states the closest-point argument when projection is nonzero.

## New checked prerequisite

The scratch module compares the actual `signedHermitian true` with the actual Mathlib Euclidean inner product via `WithLp.toLp 2`; the order of arguments is reversed because Lean's complex inner product is conjugate-linear in its first slot. It proves compact diagonal positivity and Cauchy–Schwarz without assuming a metric law.

The principal result is `CompactProjectionOptimalityDraft.compact_projection_optimal`:

```
x ≠ 0 → p ≠ 0 → y ≠ 0 → projected true x p ≠ 0 →
signedHermitian true y p = 0 →
  (GramTriangle.pairEta true x y).re ≤
    (GramTriangle.pairEta true x (projected true x p)).re
```

This is a genuine maximum over every actual nonzero incident representative in the polar plane. Incidence of the maximizing projection is supplied in `compact_projection_cases`. The proof factors through actual Cauchy–Schwarz, not an assumed optimum, and `projected_pair_attains` proves attainment of the upper bound.

The zero branch is `zero_projection_incident_pairings`: if the actual projection vanishes, every incident pairing `h(x,y)` and every corresponding pair modulus is zero. No nonexistent projective class of the zero vector is formed. `compact_projection_cases` packages both exhaustive branches.

`compact_pairEta_range` also proves that the real normalized pair modulus lies in `[0,1]` for nonzero compact representatives. Thus the argument of a future square-root/arccos readout has the correct domain. This does not identify that readout with a Fubini–Study geodesic metric.

Representative rescaling is already proved in `Concise.QuadranceSpread.pairEta_rescaling`; the new extremal statement is therefore about the source's actual invariant ratio, not an unrelated optimization functional.

## Owning geometry still missing

Pinned source searches found no Fubini–Study distance, metric-space structure, or Riemannian identification on the actual `Projectivization ℂ (Fin 3 → ℂ)` in Drk, Concise, or the pinned Mathlib. No new distance definition was introduced to make the desired formula true by definition.

Relevant existing infrastructure and its boundary:

- Mathlib `LinearAlgebra/Projectivization/Basic.lean` supplies the actual quotient of nonzero vectors, and `Subspace.lean` supplies actual projective subspaces. They do not provide the required metric.
- Mathlib `Analysis/InnerProductSpace/PiL2.lean` supplies the Euclidean carrier/inner product used by the checked prerequisite. `Projection/Basic.lean:249` (`Submodule.starProjection_minimal`) proves Hilbert norm-distance minimization in a vector subspace. That is not a CP² Fubini–Study closest-projective-point theorem.
- Mathlib `Geometry/Manifold/Riemannian/Basic.lean:82` records a distance as the infimum of path lengths; its general `EMetricSpace.ofRiemannianMetric` construction is available around536. No CP² chart/tangent metric instance and source-normalized geodesic formula were found.
- Mathlib `Topology/MetricSpace/HausdorffDistance.lean:573` defines `Metric.infDist`, with `infDist_eq_iInf` and `infDist_le_dist_of_mem`; it can express distance to the actual polar projective line once the owning metric is constructed.
- Drk `KernelGeometryCover.lean:123` defines `MetricFromKernel` as an input equality between an already existing metric and a readout. Using that as a premise here would assume the missing identification.
- Drk `KernelGeometryCover.lean:354` / `CH2MetricReadout` and `CH2Distance` provide a noncompact arcosh readout; their comments explicitly do not claim a metric-space instance. They do not supply compact Fubini–Study geometry.
- Drk `CompactCubicQuotientMetric.lean` proves minimum coefficient energy in a ten-dimensional kernel-section evaluation fiber. Its carrier and minimization problem differ from distance to a projective line, so it is not a supplier of4194.

## Precise next theorem queue

1. Construct/identify the actual CP² Fubini–Study metric with the source's normalization. Prove the global nonzero-representative pair formula `d_FS([x],[y]) = arccos(sqrt((pairEta true x y).re))`, range `[0,π/2]`, and its identification with the source-normalized Riemannian/geodesic distance. Merely naming an arccos quotient a distance is insufficient.
2. Define the actual polar line as the projectivization of the compact Hermitian kernel; prove it is nonempty for `p≠0` (dimension two). This is needed for the point-to-set infimum, particularly in the zero-projection branch.
3. For nonzero projection, combine the new overlap maximum with monotonicity of arccos/sqrt and the proven pair-distance formula to show that its actual projective point realizes `Metric.infDist`. Mathlib's `Real.strictAntiOn_arccos` and infimum APIs are available.
4. For zero projection, use the new vanishing theorem and nonempty polar line to prove all its point distances equal `π/2`, hence the infimum is `π/2`.
5. Apply `sin²+cos²=1`, the above attainment/zero branch, and existing QS identities to prove4194 globally. Then combine the already proved noncompact and residual-norm clauses for the whole named corollary.

## Normalization issue to preserve

Source300–310 explicitly uses `cos² d_+ = η_+` with the usual Fubini–Study normalization. Source4194 is consistent with it. The later table8439–8440 prints compact readout `2 arccos sqrt(η_+)`. This is a factor-two inconsistency or an undocumented normalization change. With the latter convention, the point-line formula would require `sin²(d/2)`, not `sin² d`. Do not silently identify the two conventions or use the later table to select the metric for4194.

The whole4190 source claim remains open pending the actual FS metric/geodesic identification and distance-to-set construction. Only its algebraic components and the new compact extremal prerequisite are currently proved; internal ProofMember membership for the new geometric theorem is not claimed.
