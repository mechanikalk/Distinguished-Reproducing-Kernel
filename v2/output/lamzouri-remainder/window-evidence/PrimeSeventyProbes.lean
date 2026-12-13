import PrimeSeventyBall

/-!
# Reading the selected real slice with two compact-dual probes

On this slice both chart coordinates are real. Cubing is injective over
the reals, so the two axis probes separate the finite points. Changing
the signs of the probes exchanges the compact and ball denominators.
-/

noncomputable section
namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.PrimeChart (Tangent normalizedCompactKernel)
local instance : Fact pR.Prime := ⟨p256_field_prime⟩

def ballKernel (u v : Tangent) : ℂ :=
  ((1 - (u.1 * star v.1 + u.2 * star v.2))^3)⁻¹

theorem dual_probe (u v : Tangent) : ballKernel u v = normalizedCompactKernel u (-v) := by
  simp only [ballKernel, normalizedCompactKernel, Prod.fst_neg, Prod.snd_neg, star_neg,
    mul_neg, sub_eq_add_neg, neg_add]

def probePair (r : ℝ) (P : P256.E.Point) : ℂ × ℂ :=
  (normalizedCompactKernel (placement P) (r,0),
   normalizedCompactKernel (placement P) (0,r))

private def signal (r t : ℝ) : ℂ := (↑(((1 + t*r)^3)⁻¹ : ℝ) : ℂ)

private theorem signal_inj {r : ℝ} (hr : r ≠ 0) : Function.Injective (signal r) := by
  intro x y h
  have he : (1 + x*r)^3 = (1 + y*r)^3 := inv_injective (Complex.ofReal_injective h)
  have ht : 1 + x*r = 1 + y*r := (show Odd 3 by decide).pow_injective he
  exact mul_right_cancel₀ hr (add_left_cancel ht)

theorem probe_formula (r : ℝ) (P : P256.E.Point) :
    probePair r P =
      (signal r ((abscissa P : ℝ) / ordinate P), signal r (ordinate P)⁻¹) := by
  simp [probePair, normalizedCompactKernel, placement, signal]

theorem probe_injective {r : ℝ} (hr : r ≠ 0) : Function.Injective (probePair r) := by
  intro P Q he
  rw [probe_formula, probe_formula, Prod.mk.injEq] at he
  apply placement_injective
  exact Prod.ext (congrArg Complex.ofReal (signal_inj hr he.1))
    (congrArg Complex.ofReal (signal_inj hr he.2))

theorem half_probes :
    Function.Injective (probePair (1/2)) ∧
    Function.Injective (fun P : P256.E.Point =>
      (ballKernel (placement P) (1/2,0), ballKernel (placement P) (0,1/2))) := by
  refine ⟨probe_injective (by norm_num), ?_⟩
  have he (P : P256.E.Point) :
      (ballKernel (placement P) (1/2,0), ballKernel (placement P) (0,1/2)) =
        probePair (-(1/2)) P := by
    simp [dual_probe,probePair]
  simp_rw [he]
  exact probe_injective (by norm_num)

private theorem interval_pos (x : ℝ) (hx : x^2 < 1) (r : ℝ) (hr : r^2 < 1) :
    0 < 1 + x*r := by
  nlinarith [sq_nonneg (x+r)]

/-- Denominators cannot vanish inside the ball for the real axis probes. -/
theorem probe_regular (r : ℝ) (hr : r^2 < 1) (P : P256.E.Point) :
    (probePair r P).1 ≠ 0 ∧ (probePair r P).2 ≠ 0 := by
  have hp := placement_inside P
  simp only [placement, Complex.normSq_ofReal, ← sq] at hp
  let x := (abscissa P : ℝ) / ordinate P
  let y := (ordinate P)⁻¹
  have hx : x^2 < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg y)) hp
  have hy : y^2 < 1 := lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg x)) hp
  have hn (t : ℝ) (h : t^2 < 1) : signal r t ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (interval_pos t h r hr).ne'))
  rw [probe_formula]
  exact ⟨hn x hx, hn y hy⟩

#print axioms dual_probe
#print axioms probe_formula
#print axioms probe_injective
#print axioms half_probes
#print axioms probe_regular

end CompactDualSpectrum.Seventy

