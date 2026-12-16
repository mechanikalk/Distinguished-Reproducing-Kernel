import Concise.NoncompactPairing

/-! Finite algebraic interpolation for cubic diagonal recovery.
This experimental successor is outside the fixed119-source integration. -/
noncomputable section
namespace Concise.AlgebraicPhase

/-- Six samples and a shared nonzero constant determine a quadratic whose
cube is measured. This step uses no continuity or neighborhood argument. -/
theorem quadratic_of_six_cube_samples (c a b d e : ℂ) (hc : c ≠ 0)
    (h1 : (c + a + b)^3 = (c + d + e)^3)
    (hm1 : (c - a + b)^3 = (c - d + e)^3)
    (h2 : (c + 2*a + 4*b)^3 = (c + 2*d + 4*e)^3)
    (hm2 : (c - 2*a + 4*b)^3 = (c - 2*d + 4*e)^3)
    (h3 : (c + 3*a + 9*b)^3 = (c + 3*d + 9*e)^3)
    (hm3 : (c - 3*a + 9*b)^3 = (c - 3*d + 9*e)^3) :
    a = d ∧ b = e := by
  have ha : a = d := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    linear_combination (45 * (h1 - hm1) - 9 * (h2 - hm2) + (h3 - hm3)) / 180
  subst d
  refine ⟨rfl, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hc)
  linear_combination (270 * (h1 + hm1) - 27 * (h2 + hm2) + 2 * (h3 + hm3)) / 1080

end Concise.AlgebraicPhase
