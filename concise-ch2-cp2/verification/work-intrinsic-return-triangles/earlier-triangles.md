# Earlier triangle statements and the affine proofs

The historical ledger still marks these exact 53 signatures as open. They use the earlier homogeneous, complex or analytic definitions. The entries below compare mathematical content only. The links lead to the proofs. All their signatures are in the [inventory](triangles-inventory.md).

## 1. gramMatrix affine

The native definitions start at affine lifts and expand the determinant directly. The general comparison of coordinate representations remains separate.

[tg_form](ReturnTriangleBase.lean#L50) · [tg_eta](ReturnTriangleBase.lean#L55) · [tg_det](ReturnTriangleBase.lean#L72) · [tg_model_metric_iff](ReturnTriangleModel.lean#L129)

- `Concise.GramTriangle.gramMatrix_affine`
- `Concise.GramTriangle.pairEta_affine`
- `Concise.GramTriangle.normalizedGramDeterminant_affine`

## 2. normalized gram identity

The six signed terms give the affine identity. The trace uses the involution. Its interpretation as twice the real part over ℂ is outside this proof.

[tg_gram_identity](ReturnTriangleGram.lean#L119) · [tg_gram_trace](ReturnTriangleGram.lean#L139)

- `Concise.GramTriangle.normalized_gram_identity`
- `Concise.GramTriangle.signed_three_point_gram_identity`
- `Concise.GramTriangle.normalized_gram_identity_realPart`

## 3. first gram

The witnesses use the same family of small radii on both signs, with different compact coordinates from the historical example. Individual matrix and cyclic values from the old examples are not asserted.

[tg_example](ReturnTriangleExample.lean#L92) · [tg_data_distinct](ReturnTriangleDataGram.lean#L106)

- `Concise.TrianglePhase.first_gram`
- `Concise.TrianglePhase.second_gram`
- `Concise.TrianglePhase.first_normalizedDet`
- `Concise.TrianglePhase.second_normalizedDet`
- `Concise.TrianglePhase.first_omega`
- `Concise.TrianglePhase.second_omega`
- `Concise.TrianglePhase.first_omega_ne_zero`
- `Concise.TrianglePhase.second_omega_ne_zero`

## 4. pairPacket from gram

The entries are defined by the expanded formulas. No matrix library is used.

[tg_eta](ReturnTriangleBase.lean#L55) · [tg_gram](ReturnTriangleBase.lean#L65) · [tg_det](ReturnTriangleBase.lean#L72)

- `Concise.TrianglePhase.pairPacket_from_gram`
- `Concise.TrianglePhase.normalizedDet_from_gram`

## 5. first affine coordinate

Both coordinates are affine by construction. The conversion from homogeneous vectors is omitted.

[tg_form](ReturnTriangleBase.lean#L50)

- `Concise.TrianglePhase.first_affine_coordinate`
- `Concise.TrianglePhase.second_affine_coordinate`
- `Concise.TrianglePhase.affineTail_lift`
- `Concise.TrianglePhase.first_affine`
- `Concise.TrianglePhase.second_affine`

## 6. first chart

The example provides nonzero diagonal norms, domains and nonzero determinants. These are algebraic checks on the new witnesses. Analytic chart predicates and the earlier coordinate identities are separate.

[tg_ex_inside](ReturnTriangleExample.lean#L32) · [tg_data](ReturnTriangleData.lean#L125) · [tg_data_nondegenerate](ReturnTriangleDataGram.lean#L70) · [tg_base_gram](ReturnTriangleGram.lean#L178)

- `Concise.TrianglePhase.first_chart`
- `Concise.TrianglePhase.second_chart`
- `Concise.TrianglePhase.first_domain`
- `Concise.TrianglePhase.second_domain`
- `Concise.TrianglePhase.first_independent`
- `Concise.TrianglePhase.second_independent`
- `Concise.TrianglePhase.first_legal`
- `Concise.TrianglePhase.second_legal`

## 7. same pair moduli

The two triangles agree in the chosen sign and differ in both determinants. Their cyclic products differ up to conjugation. The measurement and orthogonality distinction extends to every marked return plane.

[tg_data_distinct](ReturnTriangleDataGram.lean#L106) · [tg_gram_pair_iff](ReturnTriangleGram.lean#L147) · [tg_witness](ReturnTriangleWitness.lean#L51)

- `Concise.TrianglePhase.same_pair_moduli`
- `Concise.TrianglePhase.different_determinants`
- `Concise.TrianglePhase.realizable_counterexamples`
- `Concise.TrianglePhase.no_pair_modulus_rule`
- `Concise.TrianglePhase.different_real_omega`
- `Concise.TrianglePhase.distinct_conjugation_orbits`

## 8. omega normSq

The norm squared and trace versions are proved on all legal affine inputs. No real square-root norm is needed.

[tg_omega_norm](ReturnTriangleGram.lean#L100) · [tg_gram_pair_iff](ReturnTriangleGram.lean#L147)

- `Concise.TrianglePhase.omega_normSq`
- `Concise.TrianglePhase.norm_omega_of_pairPacket`
- `Concise.TrianglePhase.determinant_of_pairPacket_realOmega`

## 9. omega of pairPacket phase

Conjugacy of normalized cyclic products is used directly. No equivalence with the function into Real.Angle is claimed.

[tg_gram_orbit_iff](ReturnTriangleGram.lean#L160) · [tg_data_distinct](ReturnTriangleDataGram.lean#L106)

- `Concise.TrianglePhase.omega_of_pairPacket_phase`
- `Concise.TrianglePhase.determinant_of_pairPacket_phase`
- `Concise.TrianglePhase.different_phaseClasses`
- `Concise.TrianglePhase.legal_phase_counterexamples`

## 10. phaseClass rescaling

Homogeneous rescaling and the angle action of a signed antiunitary remain outside the affine proof.

- `Concise.TrianglePhase.phaseClass_rescaling`
- `Concise.TrianglePhase.phaseClass_antiunitary`

## 11. omega zero of pairProduct zero

Zero product forces the cyclic term to vanish and the determinant to be constant for fixed readings of either sign.

[tg_omega_zero](ReturnTriangleZero.lean#L50) · [tg_zero_fibre](ReturnTriangleZero.lean#L58)

- `Concise.TrianglePhase.omega_zero_of_pairProduct_zero`
- `Concise.TrianglePhase.determinant_fixed_on_zero_product_fiber`

## 12. zeroProduct gram

The same three affine lifts realize the readings (0, 1/4, 1/4) with nonzero area and zero cyclic product. Every compact triangle with these readings has determinant 1/2. The six-term calculation avoids equality of matrix functions.

[tg_zero_sample](ReturnTriangleZero.lean#L89) · [tg_half](ReturnTriangleZero.lean#L70)

- `Concise.TrianglePhase.zeroProduct_gram`
- `Concise.TrianglePhase.zeroProduct_legal`
- `Concise.TrianglePhase.zeroProduct_pairPacket`
- `Concise.TrianglePhase.zeroProduct_omega`
- `Concise.TrianglePhase.zeroProduct_normalizedDet`
- `Concise.TrianglePhase.zeroProduct_fiber_determinant`
- `Concise.TrianglePhase.not_every_legal_compact_fiber_varies`

## Additional generated entries

These 32 auxiliary declarations keep their earlier ledger classifications.

- `Concise.GramTriangle.gramMatrix.eq_1` · `open_types`
- `Concise.GramTriangle.normalizedGramDeterminant._proof_1` · `helper_replaced`
- `Concise.GramTriangle.normalizedGramDeterminant.eq_1` · `open_types`
- `Concise.GramTriangle.normalized_gram_identity._simp_1_2` · `open_types`
- `Concise.GramTriangle.normalized_gram_identity._simp_1_3` · `open_types`
- `Concise.GramTriangle.pairEta.eq_1` · `open_types`
- `Concise.TrianglePhase.affineTail.eq_1` · `arith_recovered`
- `Concise.TrianglePhase.first._proof_1` · `helper_replaced`
- `Concise.TrianglePhase.first.eq_1` · `open_types`
- `Concise.TrianglePhase.firstGram._proof_1` · `helper_replaced`
- `Concise.TrianglePhase.firstGram.eq_1` · `open_types`
- `Concise.TrianglePhase.omega_normSq._simp_1_1` · `open_types`
- `Concise.TrianglePhase.omega_normSq._simp_1_2` · `open_types`
- `Concise.TrianglePhase.omega_normSq._simp_1_3` · `open_filtered`
- `Concise.TrianglePhase.omega_normSq._simp_1_4` · `open_filtered`
- `Concise.TrianglePhase.omega_normSq._simp_1_5` · `open_filtered`
- `Concise.TrianglePhase.omega_normSq._simp_1_6` · `open_filtered`
- `Concise.TrianglePhase.omega_normSq._simp_1_7` · `open_filtered`
- `Concise.TrianglePhase.omega_normSq._simp_1_8` · `open_filtered`
- `Concise.TrianglePhase.omega_normSq._simp_1_9` · `open_filtered`
- `Concise.TrianglePhase.pairPacket._proof_1` · `helper_replaced`
- `Concise.TrianglePhase.second._proof_1` · `helper_replaced`
- `Concise.TrianglePhase.second._proof_2` · `helper_replaced`
- `Concise.TrianglePhase.second._proof_3` · `helper_replaced`
- `Concise.TrianglePhase.second._proof_4` · `helper_replaced`
- `Concise.TrianglePhase.second._proof_5` · `helper_replaced`
- `Concise.TrianglePhase.second._proof_6` · `helper_replaced`
- `Concise.TrianglePhase.second.eq_1` · `open_types`
- `Concise.TrianglePhase.secondGram._proof_1` · `helper_replaced`
- `Concise.TrianglePhase.secondGram._proof_2` · `helper_replaced`
- `Concise.TrianglePhase.secondGram.eq_1` · `open_types`
- `Concise.TrianglePhase.zeroProductTriangle.eq_1` · `open_types`
