import Drk.Papers.NoFreeParameters.CompactCubicSections

/-!
Incidence on the two-coordinate affine chart of the compact cubic kernel.
Two distinct rows can meet only one common column. The origin has an
empty row, and the two coordinate vectors share a column.
-/
noncomputable section
namespace Drk.FPL.CubicIncidence
open CompactCubicSections KernelJetCarrier

private theorem solve (x z w : Vec) (h : overlap x z = -1) (k : overlap x w = -1) :
    let d := star (z 0) * star (w 1) - star (z 1) * star (w 0)
    x 0 * d = star (z 1) - star (w 1) ∧
    x 1 * d = star (w 0) - star (z 0) := by
  dsimp only
  constructor
  · calc
      _ = overlap x z * star (w 1) - overlap x w * star (z 1) := by
        simp only [overlap,Fin.sum_univ_two]
        ring
      _ = _ := by rw [h,k]; ring
  · calc
      _ = overlap x w * star (z 0) - overlap x z * star (w 0) := by
        simp only [overlap,Fin.sum_univ_two]
        ring
      _ = _ := by rw [h,k]; ring

/-- If the determinant vanishes, the common value −1 forces the columns
to coincide. Otherwise the two equations fix both coordinates of the row. -/
theorem no_rectangle {x y z w : Vec}
    (hxz : overlap x z = -1) (hxw : overlap x w = -1)
    (hyz : overlap y z = -1) (hyw : overlap y w = -1) :
    x = y ∨ z = w := by
  obtain ⟨x0,x1⟩ := solve x z w hxz hxw
  obtain ⟨y0,y1⟩ := solve y z w hyz hyw
  by_cases hd : star (z 0) * star (w 1) - star (z 1) * star (w 0) = 0
  · right
    rw [hd,mul_zero] at x0 x1
    funext j
    fin_cases j
    · exact star_injective (sub_eq_zero.mp x1.symm).symm
    · exact star_injective (sub_eq_zero.mp x0.symm)
  · left
    funext j
    fin_cases j
    · exact mul_right_cancel₀ hd (x0.trans y0.symm)
    · exact mul_right_cancel₀ hd (x1.trans y1.symm)

theorem fork :
    ∃ x y z : Vec, x ≠ y ∧ overlap x z = -1 ∧ overlap y z = -1 := by
  refine ⟨![1,0],![0,1],![-1,-1],?_,?_,?_⟩
  · intro h
    have bad := congrFun h 0
    norm_num at bad
  · norm_num [overlap,Fin.sum_univ_two]
  · norm_num [overlap,Fin.sum_univ_two]

theorem empty_row (z : Vec) : overlap 0 z ≠ -1 := by
  rw [overlap_zero_left]
  norm_num

#print axioms no_rectangle
#print axioms fork
#print axioms empty_row
end Drk.FPL.CubicIncidence
