# Scratch equality of the natural and angular projective topologies

`CompactAngularTopologyDraft` closes the topology boundary left by the frozen angular-distance draft. Both topologies are independently defined on the same actual `Projectivization ℂ (Fin 3 → ℂ)` quotient, and every comparison theorem specifies the domain and codomain topology explicitly.

- `quotientTopology` is coinduced by `Projectivization.mk' ℂ` from the ordinary subtype topology on nonzero homogeneous vectors. Its definition contains no angular metric or distance.
- `angularTopology` is the topology supplied by the previously verified `CompactAngularDistanceDraft.angularMetric`.
- `continuous_projection_angular` proves continuity of the original representative projection into the angular metric. It uses the explicit pulled-back arccos pair-distance formula, continuity of the actual compact Hermitian pairing, and nonzero norm denominators.
- `sphereProjection_surjective` normalizes each genuine nonzero representative onto the Euclidean unit sphere and proves equality of its represented projective ray. `quotient_compact` proves natural-quotient compactness from this continuous surjection and finite-dimensional sphere compactness. This argument does not use the angular topology or its Hausdorff property.
- `quotientTopology_eq_angularTopology` proves literal equality of the two topology structures by the continuous identity from compact natural quotient to Hausdorff angular metric.
- `quotientAngularHomeomorph` retains both endpoint topology arguments explicitly. Its underlying function is the identity. `angular_projection_quotient` then derives that the original nonzero-vector projection is a quotient map for the angular topology.

The proof has no assumed topology-compatibility, compactness, continuity, metric-readout, or Fubini–Study identification premise. It uses the existing complex/module/Euclidean substrate and standard compact-to-Hausdorff theorem. Scoped `letI` declarations select the already specified topology only where Lean needs the instance; they do not define both endpoints by the same topology. Compiled route checks specifically exclude every angular-topology/distance/metric declaration from the natural-topology and compactness constructions.

The module was directly compiled with warnings treated as errors, using Lean 4.29.1 and the pinned Mathlib source. Only `/private/tmp` source/output files were written; no Lake command, network access, main-cache write, or edit to the frozen angular source was needed. The imported audit checks all public declarations and every module-owned declaration, including generated constants, with Lean's built-in axiom collector. Exact counts and file hashes are recorded in the accompanying manifest.

This remains scratch work for a subsequent integration checkpoint. It proves the natural topology compatibility, not the equality of angular distance with a separately constructed normalized Riemannian Fubini–Study path-length distance. A minimizing great-circle projective path and its identification with the manuscript's FS tangent tensor are still separate tasks. No internal ProofMember certification is claimed. CDI 4189–4210 therefore remains open as a whole at this checkpoint.

The source normalization issue is unchanged: CDI 300–310 and 4190–4195 use the undoubled arccos convention, whereas the table at 8439–8440 prints twice that distance. The frozen angular metric and this topology comparison do not resolve that manuscript conflict.
