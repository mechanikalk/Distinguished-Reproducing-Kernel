import PrimeFamilyChart

/-!
# The determinant of a difference detects the distance between coordinates

The calculation takes place with D = 2C+I, hence the factor 36.
For differences of the corresponding cubic matrices the factor is 9.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse.Family

open Tower (R)

theorem difference_norm {r : ℕ} (a b c d : R r) :
    den c d * den a b * (point a b - point c d).det = -36*qNorm (a-c) (b-d) := by
  have hc : (G c d).adjugate * point c d = D (R r) * (G c d).adjugate := by
    apply ((Matrix.isUnit_iff_isUnit_det _).mpr (frame_det c d)).mul_right_cancel
    rw [mul_assoc, point_mul, ← mul_assoc, Matrix.adjugate_mul, mul_assoc, Matrix.adjugate_mul]
    simp
  have he : (G c d).adjugate * (point a b - point c d) * G a b =
      (6:R r) • P (a-c) (b-d) * S (R r) := by
    rw [mul_sub,sub_mul,mul_assoc,point_mul,hc,← mul_assoc,mul_assoc (D (R r)),
      relative_frame]
  have hs : (S (R r)).det = -1 := by simp [S, Matrix.det_fin_two]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_adjugate,G_det,G_det,
    Matrix.det_mul,Matrix.det_smul,P_det,hs,Fintype.card_fin,show 2-1 = (1:ℕ) by decide,pow_one] at hd
  linear_combination hd

end CompactDualSpectrum.GridComparison.P256.Hesse.Family

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.difference_norm

