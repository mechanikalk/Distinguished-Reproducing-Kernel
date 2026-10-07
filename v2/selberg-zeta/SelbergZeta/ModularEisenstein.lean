import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Construction of the nonholomorphic modular Eisenstein series from primitive
integer rows. Absolute convergence for Re(s)>1 is proved from integer-lattice
bounds, and invariance under the actual SL(2,Z) action follows by reindexing.
The factor 1/2 removes the duplicate signs of a primitive row. The constant term
is proved in EisensteinConstantTerm; holomorphy is proved in EisensteinHolomorphy.
Meromorphic continuation and spectral scattering remain separate obligations.
This is not mathlib's holomorphic Eisenstein series.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open UpperHalfPlane Matrix
open scoped MatrixGroups

namespace SelbergZeta

def PrimitiveModularRow := {v : Fin 2 → ℤ // IsCoprime (v 0) (v 1)}

def primitiveModularRowEquiv (A : SL(2, ℤ)) : PrimitiveModularRow ≃ PrimitiveModularRow where
  toFun v := ⟨v.1 ᵥ* A, v.2.vecMulSL A⟩
  invFun v := ⟨v.1 ᵥ* ↑(A⁻¹), v.2.vecMulSL A⁻¹⟩
  left_inv v := by
    apply Subtype.ext
    simp only [vecMul_vecMul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, vecMul_one]
  right_inv v := by
    apply Subtype.ext
    simp only [vecMul_vecMul, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, vecMul_one]

def modularEisensteinHeight (v : Fin 2 → ℤ) (z : ℍ) : ℝ :=
  z.im / ‖(v 0 : ℂ) * (z : ℂ) + v 1‖ ^ 2

def modularEisensteinSummand (s : ℂ) (v : Fin 2 → ℤ) (z : ℍ) : ℂ :=
  (modularEisensteinHeight v z : ℂ) ^ s

def modularEisenstein (s : ℂ) (z : ℍ) : ℂ :=
  (1 / 2 : ℂ) * ∑' v : PrimitiveModularRow, modularEisensteinSummand s v.1 z

theorem modularEisensteinHeight_smul (v : Fin 2 → ℤ) (A : SL(2, ℤ)) (z : ℍ) :
    modularEisensteinHeight v (A • z) = modularEisensteinHeight (v ᵥ* A) z := by
  have he := EisensteinSeries.eisSummand_SL2_apply (-1) v A z
  simp only [EisensteinSeries.eisSummand, neg_neg, zpow_one, zpow_neg_one] at he
  unfold modularEisensteinHeight
  rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq, he,
    norm_mul, norm_inv, mul_pow, inv_pow]
  have hd : ‖denom A z‖ ≠ 0 := norm_ne_zero_iff.mpr (denom_ne_zero A z)
  by_cases hv : ‖(((v ᵥ* (A : Matrix (Fin 2) (Fin 2) ℤ)) 0 : ℤ) : ℂ) *
      (z : ℂ) + (v ᵥ* (A : Matrix (Fin 2) (Fin 2) ℤ)) 1‖ = 0
  · simp only [hv, zero_pow (by norm_num : 2 ≠ 0), mul_zero, div_zero]
  · field_simp

/-- Automorphy is proved by a bijection of actual primitive integer rows. -/
theorem modularEisenstein_invariant (s : ℂ) (A : SL(2, ℤ)) (z : ℍ) :
    modularEisenstein s (A • z) = modularEisenstein s z := by
  unfold modularEisenstein
  congr 1
  calc
    _ = ∑' v : PrimitiveModularRow,
        modularEisensteinSummand s (primitiveModularRowEquiv A v).1 z := by
      apply tsum_congr
      intro v
      unfold modularEisensteinSummand
      rw [modularEisensteinHeight_smul]
      rfl
    _ = _ := (primitiveModularRowEquiv A).tsum_eq
      (fun v : PrimitiveModularRow ↦ modularEisensteinSummand s v.1 z)

theorem norm_modularEisensteinSummand {s : ℂ} (hs : 1 < s.re)
    (v : Fin 2 → ℤ) (z : ℍ) :
    ‖modularEisensteinSummand s v z‖ =
      z.im ^ s.re * ‖(v 0 : ℂ) * (z : ℂ) + v 1‖ ^ (-(2 * s.re)) := by
  unfold modularEisensteinSummand modularEisensteinHeight
  rw [Complex.norm_cpow_eq_rpow_re_of_nonneg (div_nonneg z.im_pos.le (sq_nonneg _))
    (by linarith : s.re ≠ 0), Real.div_rpow z.im_pos.le (sq_nonneg _),
    ← Real.rpow_natCast_mul (norm_nonneg _) 2 s.re,
    Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
  norm_num

/-- Absolute convergence on the whole integer lattice, including the harmless zero row. -/
theorem summable_norm_modularEisensteinSummand {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    Summable (fun v : Fin 2 → ℤ ↦ ‖modularEisensteinSummand s v z‖) := by
  have hb := (EisensteinSeries.summable_one_div_norm_rpow (by linarith : 2 < 2 * s.re)).mul_left
    (z.im ^ s.re * (EisensteinSeries.r z) ^ (-(2 * s.re)))
  apply hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro v
  rw [norm_modularEisensteinSummand hs]
  calc
    _ ≤ z.im ^ s.re * ((EisensteinSeries.r z) ^ (-(2 * s.re)) * ‖v‖ ^ (-(2 * s.re))) :=
      mul_le_mul_of_nonneg_left (EisensteinSeries.summand_bound z (by linarith) v)
        (Real.rpow_nonneg z.im_pos.le _)
    _ = _ := by ring

theorem modularEisenstein_absolutely_convergent {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    Summable (fun v : PrimitiveModularRow ↦ ‖modularEisensteinSummand s v.1 z‖) :=
  (summable_norm_modularEisensteinSummand hs z).subtype _

theorem modularEisenstein_hasSum {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    HasSum (fun v : PrimitiveModularRow ↦ (1 / 2 : ℂ) * modularEisensteinSummand s v.1 z)
      (modularEisenstein s z) :=
  (modularEisenstein_absolutely_convergent hs z).of_norm.hasSum.mul_left _

end SelbergZeta
