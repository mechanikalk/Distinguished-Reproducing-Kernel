import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic

/-! Analytic last step only: the displayed overlap bound is an explicit premise.
It is not assumed as a geometric triangle inequality, and this helper alone
does not construct a metric. The source's noncompact scale is two. -/
namespace Concise.ArcoshTriangleDraft

theorem two_arcosh_triangle_of_overlap_bound (a b c : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hbound : c ≤ a * b + Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1)) :
    2 * Real.arcosh c ≤ 2 * Real.arcosh a + 2 * Real.arcosh b := by
  have hs : 0 ≤ Real.arcosh a + Real.arcosh b :=
    add_nonneg (Real.arcosh_nonneg ha) (Real.arcosh_nonneg hb)
  have hcosh : c ≤ Real.cosh (Real.arcosh a + Real.arcosh b) := by
    simpa only [Real.cosh_add, Real.cosh_arcosh ha, Real.cosh_arcosh hb,
      Real.sinh_arcosh ha, Real.sinh_arcosh hb] using hbound
  have hmono := (Real.arcosh_le_arcosh (by linarith : 0 < c)
    (Real.cosh_pos (Real.arcosh a + Real.arcosh b))).mpr hcosh
  rw [Real.arcosh_cosh hs] at hmono
  linarith

end Concise.ArcoshTriangleDraft
