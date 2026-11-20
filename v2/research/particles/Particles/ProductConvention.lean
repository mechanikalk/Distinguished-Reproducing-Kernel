import Particles.RankPairQuotient

/-! The standard product-determinant covering map. This also records exactly
which symmetry group the quotient describes. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ProductConvention
open Particles.UnitaryTools Particles.DeterminantComparison Particles.RankPairQuotient

def productCover : Cover →* ProductGroup where
  toFun x := ⟨(scalar CarrierIndex (x.2.2 ^ 2) * x.1.val,
      scalar FrameIndex (x.2.2 ^ 3)⁻¹ * x.2.1.val), by
    change det CarrierIndex _ * det FrameIndex _ = 1
    simp [show det CarrierIndex x.1.val = 1 from x.1.property,
      show det FrameIndex x.2.1.val = 1 from x.2.1.property, ← pow_mul]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [scalar, mul_pow, smul_smul, mul_comm]

theorem productCover_surjective : Function.Surjective productCover := by
  intro p
  let z := sixthRoot (det CarrierIndex p.val.1)
  have hz : z ^ 6 = det CarrierIndex p.val.1 := sixthRoot_pow _
  have hp : det CarrierIndex p.val.1 * det FrameIndex p.val.2 = 1 := p.property
  let A : SU CarrierIndex := ⟨scalar CarrierIndex (z ^ 2)⁻¹ * p.val.1, by
    change det CarrierIndex _ = 1
    simp only [map_mul, det_scalar, Fintype.card_sum, Fintype.card_fin, inv_pow, ← pow_mul]
    norm_num only at *
    rw [hz, inv_mul_cancel]⟩
  let B : SU FrameIndex := ⟨scalar FrameIndex (z ^ 3) * p.val.2, by
    change det FrameIndex _ = 1
    simpa [← pow_mul, hz] using hp⟩
  refine ⟨(A, B, z), ?_⟩
  apply Subtype.ext
  apply Prod.ext <;> simp [A, B, productCover, ← mul_assoc]

theorem mem_product_kernel (x : Cover) : x ∈ productCover.ker ↔
    x.2.2 ^ 6 = 1 ∧
    x.1.val = scalar CarrierIndex (x.2.2 ^ 2)⁻¹ ∧
    x.2.1.val = scalar FrameIndex (x.2.2 ^ 3) := by
  constructor
  · intro h
    have hpair : (productCover x).val = 1 := congrArg Subtype.val h
    have hA : scalar CarrierIndex (x.2.2 ^ 2) * x.1.val = 1 := congrArg Prod.fst hpair
    have hB : scalar FrameIndex (x.2.2 ^ 3)⁻¹ * x.2.1.val = 1 := congrArg Prod.snd hpair
    have hd := congrArg (det CarrierIndex) hA
    have hz : x.2.2 ^ 6 = 1 := by
      simpa [show det CarrierIndex x.1.val = 1 from x.1.property, ← pow_mul] using hd
    exact ⟨hz, by simpa using (inv_eq_iff_mul_eq_one.mpr hA).symm,
      by simpa using (inv_eq_iff_mul_eq_one.mpr hB).symm⟩
  · rintro ⟨_, hA, hB⟩
    apply Subtype.ext
    apply Prod.ext <;> simp [productCover, hA, hB]

/-- The sign change in the SU(2) center does not change the six kernel elements. -/
theorem product_kernel_eq : productCover.ker = cover.ker := by
  ext x
  rw [mem_product_kernel, mem_cover_kernel]
  by_cases hz : x.2.2 ^ 6 = 1
  · have h3 : (x.2.2 ^ 3)⁻¹ = x.2.2 ^ 3 := by
      apply inv_eq_iff_mul_eq_one.mpr
      simpa [← pow_add] using hz
    rw [h3]
  · simp [hz]

/-- The explicit standard map gives the product-convention quotient. -/
def standardQuotientEquiv : Cover ⧸ cover.ker ≃* ProductGroup :=
  (QuotientGroup.quotientMulEquivOfEq product_kernel_eq.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective productCover productCover_surjective)

theorem kernel_commutes (x : cover.ker) (y : Cover) : x.val * y = y * x.val := by
  have hx := (mem_cover_kernel x.val).mp x.property
  apply Prod.ext
  · apply Subtype.ext
    change x.val.1.val * y.1.val = y.1.val * x.val.1.val
    rw [hx.2.1]
    exact scalar_commute _ _ _
  · apply Prod.ext
    · apply Subtype.ext
      change x.val.2.1.val * y.2.1.val = y.2.1.val * x.val.2.1.val
      rw [hx.2.2]
      exact scalar_commute _ _ _
    · exact mul_comm _ _

/-- The actual shared U(2) image is a proper subgroup of comparison automorphisms. -/
theorem shared_not_surjective : ¬ Function.Surjective shared := by
  let minusOne : Circle := ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let A := SharedCarrierFrame.carrier (scalar FrameIndex minusOne)
  have hA : det CarrierIndex A = 1 := by
    rw [SharedCarrierFrame.carrier_det, det_scalar]
    apply Circle.ext
    norm_num [minusOne]
  let p : DeterminantComparison.Group := ⟨(A, 1), (mem_group _).mpr (by simpa using hA)⟩
  intro h
  obtain ⟨B, hB⟩ := h p
  have hb : B = 1 := congrArg (fun q : DeterminantComparison.Group => q.val.2) hB
  have ha : SharedCarrierFrame.carrier B = A :=
    congrArg (fun q : DeterminantComparison.Group => q.val.1) hB
  rw [hb, map_one] at ha
  have he := congrArg (fun V : U CarrierIndex => V.val (Sum.inl 0) (Sum.inl 0)) ha
  norm_num [A, SharedCarrierFrame.carrier, Drk.FPL.IntrinsicDeterminantLine.carrier,
    scalar, minusOne] at he

end Particles.ProductConvention
