import Particles.ProductConvention
import Particles.ChargeArithmetic

/-! Descent is proved from the computed kernel, not assumed as a closure axiom.
The explicit representations below come from the two fundamental matrix actions
and the circle character. Their descent conditions do not select a particle list. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ChargeDescent
open Particles.UnitaryTools Particles.RankPairQuotient

def Descends {M : Type*} [Monoid M] (ρ : Cover →* M) : Prop :=
  ∃ ψ : DeterminantComparison.Group →* M, ψ.comp cover = ρ

def descend {M : Type*} [Monoid M] (ρ : Cover →* M) (h : cover.ker ≤ ρ.ker) :
    DeterminantComparison.Group →* M :=
  (QuotientGroup.lift cover.ker ρ h).comp quotientEquiv.symm.toMonoidHom

theorem descend_apply {M : Type*} [Monoid M] (ρ : Cover →* M)
    (h : cover.ker ≤ ρ.ker) (x : Cover) : descend ρ h (cover x) = ρ x := by
  have hx : quotientEquiv (QuotientGroup.mk x) = cover x := rfl
  change QuotientGroup.lift cover.ker ρ h (quotientEquiv.symm (cover x)) = _
  rw [← hx, MulEquiv.symm_apply_apply]
  rfl

theorem descends_iff {M : Type*} [Monoid M] (ρ : Cover →* M) :
    Descends ρ ↔ cover.ker ≤ ρ.ker := by
  constructor
  · rintro ⟨ψ, rfl⟩ x hx
    change ψ (cover x) = 1
    rw [show cover x = 1 from hx, map_one]
  · intro h
    exact ⟨descend ρ h, MonoidHom.ext (descend_apply ρ h)⟩

theorem descent_unique {M : Type*} [Monoid M]
    (ψ χ : DeterminantComparison.Group →* M)
    (h : ψ.comp cover = χ.comp cover) : ψ = χ := by
  ext p
  obtain ⟨x, rfl⟩ := cover_surjective p
  exact DFunLike.congr_fun h x

def central : mu6 →* Cover := cover.ker.subtype.comp kernelEquivMu6.symm.toMonoidHom

@[simp] theorem central_phase (z : mu6) : (central z).2.2 = z.val := by
  have h := kernelEquivMu6.apply_symm_apply z
  exact congrArg Subtype.val h

theorem central_color (z : mu6) : (central z).1.val = scalar CarrierIndex (z.val ^ 2)⁻¹ := by
  have h := (mem_cover_kernel (central z)).mp (kernelEquivMu6.symm z).property
  simpa using h.2.1

theorem central_frame (z : mu6) : (central z).2.1.val = scalar FrameIndex (z.val ^ 3)⁻¹ := by
  have h := (mem_cover_kernel (central z)).mp (kernelEquivMu6.symm z).property
  simpa using h.2.2

theorem descends_iff_central {M : Type*} [Monoid M] (ρ : Cover →* M) :
    Descends ρ ↔ ∀ z : mu6, ρ (central z) = 1 := by
  rw [descends_iff]
  constructor
  · intro h z
    exact h (kernelEquivMu6.symm z).property
  · intro h x hx
    have he : central (kernelEquivMu6 ⟨x, hx⟩) = x :=
      congrArg Subtype.val (kernelEquivMu6.symm_apply_apply ⟨x, hx⟩)
    rw [← he]
    exact h _

/-- A scalar unitary matrix detects its circle phase on any nonzero carrier. -/
theorem scalar_eq_one_iff (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n]
    (z : Circle) : scalar n z = 1 ↔ z = 1 := by
  constructor
  · intro h
    let i : n := Classical.choice inferInstance
    have hi := congrArg (fun A : U n => A.val i i) h
    apply Circle.ext
    simpa [scalar] using hi
  · rintro rfl
    exact map_one _

/-- Honest circle characters for every integer weight. -/
def lineWeight (k : ℤ) : Cover →* Circle where
  toFun x := x.2.2 ^ k
  map_one' := one_zpow k
  map_mul' _ _ := mul_zpow _ _ _

/-- Fundamental carrier action twisted by an integer circle weight. -/
def colorWeight (k : ℤ) : Cover →* U CarrierIndex where
  toFun x := scalar CarrierIndex (x.2.2 ^ k) * x.1.val
  map_one' := by simp
  map_mul' x y := by
    apply Subtype.ext
    simp [scalar, mul_zpow, smul_smul, mul_comm]

/-- Fundamental frame action twisted by an integer circle weight. -/
def frameWeight (k : ℤ) : Cover →* U FrameIndex where
  toFun x := scalar FrameIndex (x.2.2 ^ k) * x.2.1.val
  map_one' := by simp
  map_mul' x y := by
    apply Subtype.ext
    simp [scalar, mul_zpow, smul_smul, mul_comm]

theorem colorWeight_central (k : ℤ) (z : mu6) :
    colorWeight k (central z) = scalar CarrierIndex (z.val ^ (k - 2)) := by
  change scalar CarrierIndex ((central z).2.2 ^ k) * (central z).1.val = _
  rw [central_phase, central_color, ← map_mul]
  apply congrArg (scalar _)
  simp [zpow_sub]
  rfl

theorem frameWeight_central (k : ℤ) (z : mu6) :
    frameWeight k (central z) = scalar FrameIndex (z.val ^ (k - 3)) := by
  change scalar FrameIndex ((central z).2.2 ^ k) * (central z).2.1.val = _
  rw [central_phase, central_frame, ← map_mul]
  apply congrArg (scalar _)
  simp [zpow_sub]
  rfl

theorem lineWeight_descends (k : ℤ) : Descends (lineWeight k) ↔ (6 : ℤ) ∣ k := by
  rw [descends_iff_central]
  simpa [lineWeight] using sixth_root_character_iff k

theorem colorWeight_descends (k : ℤ) : Descends (colorWeight k) ↔ (6 : ℤ) ∣ k - 2 := by
  rw [descends_iff_central]
  simp_rw [colorWeight_central, scalar_eq_one_iff]
  exact sixth_root_character_iff _

theorem frameWeight_descends (k : ℤ) : Descends (frameWeight k) ↔ (6 : ℤ) ∣ k - 3 := by
  rw [descends_iff_central]
  simp_rw [frameWeight_central, scalar_eq_one_iff]
  exact sixth_root_character_iff _

/-- The existing carrier action has integer weight 2, hence normalized weight 1/3. -/
theorem carrier_pullback (x : Cover) : colorWeight 2 x = (cover x).val.1 := by
  rfl

/-- The existing frame action has integer weight 3, hence normalized weight 1/2. -/
theorem frame_pullback (x : Cover) : frameWeight 3 x = (cover x).val.2 := by
  rfl

/-- The common determinant line has weight 6. -/
theorem determinant_pullback (x : Cover) :
    det CarrierIndex (cover x).val.1 = lineWeight 6 x := by
  simp [cover, lineWeight, (show det CarrierIndex x.1.val = 1 from x.1.property), ← pow_mul]
  rfl

/-- The two frame conventions yield exactly the same integer congruence. -/
theorem convention_congruence (t w k : ℤ) :
    (6 : ℤ) ∣ k - 2*t - 3*w ↔ (6 : ℤ) ∣ k - 2*t + 3*w := by
  constructor <;> rintro ⟨m, hm⟩
  · exact ⟨m + w, by omega⟩
  · exact ⟨m - w, by omega⟩

/-- Compatibility with the previously isolated arithmetic definition. -/
theorem centralCongruence_iff (t w k : ℤ) :
    ChargeArithmetic.centralCongruence t w k ↔ (6 : ℤ) ∣ k - 2*t - 3*w := by
  rw [ChargeArithmetic.centralCongruence, ← Int.dvd_iff_emod_eq_zero,
    convention_congruence]

/-- The standard product cover has exactly the same descent criterion. -/
def ProductDescends {M : Type*} [Monoid M] (ρ : Cover →* M) : Prop :=
  ∃ ψ : DeterminantComparison.ProductGroup →* M,
    ψ.comp ProductConvention.productCover = ρ

theorem product_descends_iff {M : Type*} [Monoid M] (ρ : Cover →* M) :
    ProductDescends ρ ↔ Descends ρ := by
  rw [descends_iff]
  constructor
  · rintro ⟨ψ, rfl⟩ x hx
    change ψ (ProductConvention.productCover x) = 1
    have hp : x ∈ ProductConvention.productCover.ker := by
      rw [ProductConvention.product_kernel_eq]
      exact hx
    rw [show ProductConvention.productCover x = 1 from hp, map_one]
  · intro h
    let ψ := (QuotientGroup.lift cover.ker ρ h).comp
      ProductConvention.standardQuotientEquiv.symm.toMonoidHom
    refine ⟨ψ, ?_⟩
    ext x
    have hx : ProductConvention.standardQuotientEquiv (QuotientGroup.mk x) =
        ProductConvention.productCover x := rfl
    change QuotientGroup.lift cover.ker ρ h
      (ProductConvention.standardQuotientEquiv.symm (ProductConvention.productCover x)) = _
    rw [← hx, MulEquiv.symm_apply_apply]
    rfl

/-- In the product convention the frame is the dual frame, with weight -3. -/
theorem dual_frame_pullback (x : Cover) :
    frameWeight (-3) x = (ProductConvention.productCover x).val.2 := by
  change scalar FrameIndex (x.2.2 ^ (-3 : ℤ)) * x.2.1.val =
    scalar FrameIndex (x.2.2 ^ (3 : ℕ))⁻¹ * x.2.1.val
  rw [zpow_neg]
  rfl

def normalizedWeight (k : ℤ) : ℚ := (k : ℚ) / 6

/-- Charge descent fixes a rational weight modulo integers, not a preferred representative. -/
theorem normalizedWeight_class (a k : ℤ) :
    (6 : ℤ) ∣ k - a ↔ ∃ m : ℤ,
      normalizedWeight k = normalizedWeight a + m := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hq : (k : ℚ) - a = 6 * m := by exact_mod_cast hm
    dsimp [normalizedWeight]
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hq : (k : ℚ) - a = 6 * m := by
      dsimp [normalizedWeight] at hm
      linarith
    exact_mod_cast hq

theorem normalized_central_congruence (t w k : ℤ) :
    ChargeArithmetic.centralCongruence t w k ↔
      ∃ m : ℤ, normalizedWeight k = (t : ℚ)/3 - (w : ℚ)/2 + m := by
  rw [ChargeArithmetic.centralCongruence, ← Int.dvd_iff_emod_eq_zero]
  have he : k - 2*t + 3*w = k - (2*t - 3*w) := by ring
  rw [he, normalizedWeight_class]
  have hn : normalizedWeight (2*t - 3*w) = (t : ℚ)/3 - (w : ℚ)/2 := by
    dsimp [normalizedWeight]
    push_cast
    ring
  rw [hn]

end Particles.ChargeDescent
