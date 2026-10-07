import SelbergZeta.HyperbolicIntegral
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Algebra.Order.Floor.Ring

/-!
A fundamental domain for the actual cyclic dilation group, constructed by
rounding the logarithmic height. No fundamental-domain assertion is assumed.
This does not classify the centralizers of a general Fuchsian group.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory UpperHalfPlane Set

namespace SelbergZeta

local instance : Pow {r : ℝ // 0 < r} ℤ := DivInvMonoid.toZPow

def positiveRealValue : {r : ℝ // 0 < r} →* ℝ where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl

def dilationGenerator (L : ℝ) : {r : ℝ // 0 < r} := ⟨Real.exp L, Real.exp_pos L⟩

def dilationDomain (L : ℝ) : Set ℍ := {z | z.im ∈ Ioc 1 (Real.exp L)}

theorem existsUnique_int_translate_Ioc (x : ℝ) :
    ∃! n : ℤ, 0 < (n : ℝ) + x ∧ (n : ℝ) + x ≤ 1 := by
  have hx := Int.ceil_eq_iff.mp (rfl : ⌈x⌉ = ⌈x⌉)
  refine ⟨1 - ⌈x⌉, ?_, ?_⟩
  · simp only [Int.cast_sub, Int.cast_one]
    constructor <;> linarith
  · intro n hn
    have he : ⌈x⌉ = 1 - n := Int.ceil_eq_iff.mpr (by
      simp only [Int.cast_sub, Int.cast_one]
      constructor <;> linarith)
    omega

theorem log_height_dilation_zpow (L : ℝ) (n : ℤ) (z : ℍ) :
    Real.log (((dilationGenerator L) ^ n • z).im) = (n : ℝ) * L + Real.log z.im := by
  rw [pos_real_im]
  change Real.log (positiveRealValue ((dilationGenerator L) ^ n) * z.im) = _
  rw [map_zpow]
  change Real.log (Real.exp L ^ n * z.im) = _
  rw [Real.log_mul (zpow_ne_zero n (Real.exp_ne_zero L)) z.im_ne_zero,
    Real.log_zpow, Real.log_exp]

theorem dilation_zpow_mem_domain_iff {L : ℝ} (hL : 0 < L) (n : ℤ) (z : ℍ) :
    (dilationGenerator L) ^ n • z ∈ dilationDomain L ↔
      0 < (n : ℝ) + Real.log z.im / L ∧ (n : ℝ) + Real.log z.im / L ≤ 1 := by
  change (1 < (((dilationGenerator L) ^ n) • z).im ∧
    (((dilationGenerator L) ^ n) • z).im ≤ Real.exp L) ↔ _
  rw [← Real.log_pos_iff (im_pos _).le, ← Real.log_le_iff_le_exp (im_pos _),
    log_height_dilation_zpow]
  have he : (n : ℝ) + Real.log z.im / L = ((n : ℝ) * L + Real.log z.im) / L := by
    field_simp
  rw [he, lt_div_iff₀ hL, div_le_iff₀ hL, zero_mul, one_mul]

/-- The logarithmic-height strip is a genuine fundamental domain for all powers
of the dilation, for any measure on the upper half-plane. -/
theorem dilationDomain_isFundamentalDomain {L : ℝ} (hL : 0 < L) (μ : Measure ℍ) :
    IsFundamentalDomain (Subgroup.zpowers (dilationGenerator L)) (dilationDomain L) μ := by
  apply IsFundamentalDomain.mk'
    (measurableSet_Ioc.preimage continuous_im.measurable).nullMeasurableSet
  intro z
  obtain ⟨n, hn, huniq⟩ := existsUnique_int_translate_Ioc (Real.log z.im / L)
  refine ⟨⟨(dilationGenerator L) ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩, ?_, ?_⟩
  · exact (dilation_zpow_mem_domain_iff hL n z).mpr hn
  · intro g hg
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp g.2
    have hg' : (dilationGenerator L) ^ m • z ∈ dilationDomain L := by
      rw [hm]
      exact hg
    have he := huniq m ((dilation_zpow_mem_domain_iff hL m z).mp hg')
    apply Subtype.ext
    exact hm.symm.trans (congrArg (fun n : ℤ ↦ (dilationGenerator L) ^ n) he)

end SelbergZeta
