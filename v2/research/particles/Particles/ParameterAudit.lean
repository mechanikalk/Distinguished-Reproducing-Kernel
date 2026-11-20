import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-! Exact arithmetic in PDF 10.3-10.5. No limiting or bifurcation theorem,
nor any identification of the response ratio with a gauge coupling, is inferred. -/
namespace Particles.ParameterAudit

theorem crossover_at_boundary :
    (3/2 : ℚ)*(8/3)-4 = 0 ∧
    (3 : ℚ)/(3*(8/3)-5) = 1 ∧
    (3 : ℚ)*(8/3)-8 = 0 ∧
    (-2 : ℚ)*(3*(8/3)-5)^2 = -18 := by norm_num

/-- tan(2 theta)^2 = 4 s (1-s)/(1-2s)^2 when s=sin(theta)^2
and the denominator is nonzero. The exact rational substitution is checked. -/
theorem mixing_substitution :
    (4*(3/16 : ℚ)*(1-3/16)/(1-2*(3/16))^2) = 39/25 ∧
      (39/25 : ℚ) ≠ (5/4)^2 := by norm_num

end Particles.ParameterAudit
