import SelbergZeta.ModularEisenstein
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.Group.Int.Units

/-! Absolute reindexing of the primitive-row Eisenstein series, including the
vertical contribution and the removal of duplicate signs. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open UpperHalfPlane Matrix

namespace SelbergZeta

def primitiveEisensteinRow (s : ℂ) (c d : ℤ) (z : ℍ) : ℂ := by
  classical
  exact if IsCoprime c d then modularEisensteinSummand s ![c, d] z else 0

theorem summable_primitiveEisensteinRows {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    Summable (fun p : ℤ × ℤ ↦ primitiveEisensteinRow s p.1 p.2 z) := by
  classical
  have h := ((summable_norm_modularEisensteinSummand hs z).of_norm.indicator
    {v : Fin 2 → ℤ | IsCoprime (v 0) (v 1)}).comp_injective (finTwoArrowEquiv ℤ).symm.injective
  convert h using 1
  ext p
  simp [primitiveEisensteinRow, Set.indicator, finTwoArrowEquiv]

theorem modularEisenstein_eq_row_sum {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    modularEisenstein s z =
      (1 / 2 : ℂ) * ∑' c : ℤ, ∑' d : ℤ, primitiveEisensteinRow s c d z := by
  classical
  unfold modularEisenstein
  congr 1
  change (∑' v : {v : Fin 2 → ℤ // IsCoprime (v 0) (v 1)},
    modularEisensteinSummand s v.1 z) = _
  have hsub := tsum_subtype {v : Fin 2 → ℤ | IsCoprime (v 0) (v 1)}
    (fun v ↦ modularEisensteinSummand s v z)
  refine hsub.trans ?_
  have he := (finTwoArrowEquiv ℤ).symm.tsum_eq
    (fun v : Fin 2 → ℤ ↦ if IsCoprime (v 0) (v 1) then modularEisensteinSummand s v z else 0)
  simp only [Set.indicator_apply, Set.mem_setOf_eq]
  rw [← he]
  change (∑' p : ℤ × ℤ, primitiveEisensteinRow s p.1 p.2 z) = _
  exact (summable_primitiveEisensteinRows hs z).tsum_prod

theorem primitiveEisensteinRow_neg_neg (s : ℂ) (c d : ℤ) (z : ℍ) :
    primitiveEisensteinRow s (-c) (-d) z = primitiveEisensteinRow s c d z := by
  classical
  have he : ((-c : ℤ) : ℂ) * (z : ℂ) + (-d : ℤ) = -((c : ℂ) * z + d) := by
    push_cast
    ring
  simp only [primitiveEisensteinRow, IsCoprime.neg_left_iff, IsCoprime.neg_right_iff]
  split_ifs
  · change ((z.im / ‖((-c : ℤ) : ℂ) * (z : ℂ) + (-d : ℤ)‖ ^ 2 : ℝ) : ℂ) ^ s = _
    rw [he, norm_neg]
    rfl
  · rfl

theorem primitiveEisensteinRow_zero (s : ℂ) (d : ℤ) (z : ℍ) :
    primitiveEisensteinRow s 0 d z =
      if d = 1 ∨ d = -1 then (z.im : ℂ) ^ s else 0 := by
  classical
  simp only [primitiveEisensteinRow, isCoprime_zero_left, Int.isUnit_iff]
  split_ifs with hd
  · rcases hd with rfl | rfl <;> simp [modularEisensteinSummand, modularEisensteinHeight]
  · rfl

theorem tsum_primitiveEisensteinRow_zero (s : ℂ) (z : ℍ) :
    (∑' d : ℤ, primitiveEisensteinRow s 0 d z) = 2 * (z.im : ℂ) ^ s := by
  classical
  rw [tsum_eq_sum (s := {1, -1}) (fun d hd ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    simp [primitiveEisensteinRow_zero, hd.1, hd.2])]
  norm_num [primitiveEisensteinRow_zero, two_mul]

theorem eisenstein_row_sum_even (s : ℂ) (z : ℍ) :
    Function.Even (fun c : ℤ ↦ ∑' d : ℤ, primitiveEisensteinRow s c d z) := by
  intro c
  calc
    _ = ∑' d : ℤ, primitiveEisensteinRow s (-c) (-d) z := (Equiv.neg ℤ).tsum_eq _ |>.symm
    _ = _ := tsum_congr (fun d ↦ primitiveEisensteinRow_neg_neg s c d z)

/-- The vertical primitive rows give y^s; each positive first coordinate occurs once. -/
theorem modularEisenstein_eq_positive_rows {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    modularEisenstein s z = (z.im : ℂ) ^ s +
      ∑' c : ℕ+, ∑' d : ℤ, primitiveEisensteinRow s (c : ℤ) d z := by
  rw [modularEisenstein_eq_row_sum hs,
    tsum_int_eq_zero_add_two_mul_tsum_pnat (eisenstein_row_sum_even s z)
      (summable_primitiveEisensteinRows hs z).prod, tsum_primitiveEisensteinRow_zero]
  ring

end SelbergZeta
