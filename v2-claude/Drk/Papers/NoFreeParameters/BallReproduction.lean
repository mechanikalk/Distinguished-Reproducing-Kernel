import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
C4 on the ball: the integral reproduction of the ball kernel.

Stage 1 (this section): the disc. In polar coordinates a radial weight
times a monomial `ζ^a ζ̄^b` integrates to a radial integral times the
angular integral of `e^{i(a−b)θ}`, which vanishes unless `a = b`.
-/

noncomputable section
open MeasureTheory Set Real
open scoped Real

namespace Drk.FPL.BallReproduction

section Angular

/-- The angular integral over one turn: `2π` for the zero mode, `0` otherwise. -/
theorem angular_integral (k : ℤ) :
    (∫ θ in Ioo (-π) π, Complex.exp ((k : ℂ) * θ * Complex.I)) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const]
    show ((π - -π : ℝ) : ℂ) * (1 : ℂ) = 2 * π
    push_cast
    ring
  · have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have hf : (fun θ : ℝ => Complex.exp ((k : ℂ) * θ * Complex.I)) =
        fun θ : ℝ => Complex.exp (((k : ℂ) * Complex.I) * θ) := by
      funext θ; ring_nf
    rw [hf, integral_exp_mul_complex hc]
    have hper : Complex.exp ((k : ℂ) * Complex.I * π) =
        Complex.exp ((k : ℂ) * Complex.I * (-π : ℝ)) := by
      rw [show (k : ℂ) * Complex.I * π = (k : ℂ) * Complex.I * (-π : ℝ) + k * (2 * π * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

end Angular

section Polar

/-- The polar parametrization as a phase. -/
theorem polar_symm_eq (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem conj_exp_mul_I (θ : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- A radial weight times a monomial on the disc, in polar coordinates. -/
theorem integral_radial_monomial (F : ℝ → ℂ) (a b : ℕ) :
    (∫ ζ : ℂ, F ‖ζ‖ * (ζ ^ a * (starRingEnd ℂ ζ) ^ b)) =
      (∫ r in Ioi (0 : ℝ), (r : ℂ) * F r * (r : ℂ) ^ (a + b)) *
        ∫ θ in Ioo (-π) π, Complex.exp (((a : ℤ) - b : ℤ) * θ * Complex.I) := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hprod := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun r : ℝ => (r : ℂ) * F r * (r : ℂ) ^ (a + b))
    (fun θ : ℝ => Complex.exp (((a : ℤ) - b : ℤ) * θ * Complex.I)) (Ioi 0) (Ioo (-π) π)
  refine Eq.trans ?_ hprod
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  obtain ⟨hr, -⟩ := hp
  have hr' : (0 : ℝ) < p.1 := hr
  simp only [polar_symm_eq, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs, abs_of_pos hr', map_mul, Complex.conj_ofReal, conj_exp_mul_I, mul_pow,
    ← Complex.exp_nat_mul]
  show (p.1 : ℂ) * (F p.1 * ((p.1 : ℂ) ^ a * Complex.exp (a * (p.2 * Complex.I)) *
    ((p.1 : ℂ) ^ b * Complex.exp (b * -(p.2 * Complex.I))))) = _
  push_cast
  rw [show ((a : ℂ) - b) * p.2 * Complex.I =
    a * (p.2 * Complex.I) + (-(b * (p.2 * Complex.I))) by ring, Complex.exp_add]
  ring_nf

end Polar

section Disc

/-- The indicator of the disc of radius `R`, as a radial weight. -/
def discWeight (R : ℝ) (r : ℝ) : ℂ := if r < R then 1 else 0

/-- The radial integral against the disc indicator. -/
theorem radial_integral_disc {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (∫ r in Ioi (0 : ℝ), (r : ℂ) * discWeight R r * (r : ℂ) ^ n) =
      ((R ^ (n + 2) / (n + 2) : ℝ) : ℂ) := by
  have hfun : (fun r : ℝ => (r : ℂ) * discWeight R r * (r : ℂ) ^ n) =
      (Iio R).indicator (fun r : ℝ => ((r ^ (n + 1) : ℝ) : ℂ)) := by
    funext r
    by_cases h : r < R
    · simp [discWeight, h, indicator, pow_succ]
      ring
    · simp [discWeight, h, indicator]
  rw [hfun, setIntegral_indicator measurableSet_Iio,
    show Ioi (0 : ℝ) ∩ Iio R = Ioo 0 R from Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_ofReal, integral_pow]
  push_cast
  simp
  ring

/-- The disc moments: `∫_{|ζ|<R} ζ^a ζ̄^b = π R^{2a+2}/(a+1)` if `a = b`, else `0`. -/
theorem disc_moment {R : ℝ} (hR : 0 < R) (a b : ℕ) :
    (∫ ζ : ℂ, discWeight R ‖ζ‖ * (ζ ^ a * (starRingEnd ℂ ζ) ^ b)) =
      if a = b then ((π * R ^ (2 * a + 2) / (a + 1) : ℝ) : ℂ) else 0 := by
  rw [integral_radial_monomial, radial_integral_disc hR, angular_integral]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, if_true]
    have key : (R ^ (a + a + 2) / ((a + a + 2 : ℕ) : ℝ) : ℝ) * (2 * π) =
        π * R ^ (2 * a + 2) / (a + 1) := by
      have h1 : ((a + a + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((a : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      rw [show 2 * a + 2 = a + a + 2 by ring]
      push_cast
      ring
    exact_mod_cast key
  · have : ((a : ℤ) - b : ℤ) ≠ 0 := by
      intro h
      apply hab
      exact_mod_cast sub_eq_zero.mp h
    simp [this, hab]

end Disc

section Beta

/-- The Beta integral at natural arguments: `∫₀¹ uᵃ(1−u)ᵐ du = a! m!/(a+m+1)!`. -/
theorem beta_nat (a m : ℕ) :
    (∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ m) =
      (a.factorial * m.factorial : ℝ) / (a + m + 1).factorial := by
  have hβ := Complex.betaIntegral_eq_Gamma_mul_div (a + 1) (m + 1)
    (by simp; positivity) (by simp; positivity)
  have hint : Complex.betaIntegral (a + 1) (m + 1) =
      ((∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ m : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [add_sub_cancel_right, Complex.cpow_natCast]
    push_cast
    ring
  rw [hint] at hβ
  have hG : Complex.Gamma ((a : ℂ) + 1) * Complex.Gamma ((m : ℂ) + 1) /
      Complex.Gamma ((a : ℂ) + 1 + ((m : ℂ) + 1)) =
      ((a.factorial * m.factorial : ℝ) / (a + m + 1).factorial : ℝ) := by
    rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
      show ((a : ℂ) + 1 + ((m : ℂ) + 1)) = ((a + m + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
    push_cast
    ring
  rw [hG] at hβ
  exact_mod_cast hβ

/-- The radial Beta integral after the substitution `u = r²`:
`∫₀¹ r^{2a+1} (1−r²)ᵐ dr = a! m! / (2 (a+m+1)!)`. -/
theorem radial_beta (a m : ℕ) :
    (∫ r in (0 : ℝ)..1, r ^ (2 * a + 1) * (1 - r ^ 2) ^ m) =
      (a.factorial * m.factorial : ℝ) / (2 * (a + m + 1).factorial) := by
  have hsub : (∫ r in (0 : ℝ)..1, ((r ^ 2) ^ a * (1 - r ^ 2) ^ m) * (2 * r)) =
      ∫ u in ((0 : ℝ) ^ 2)..(1 : ℝ) ^ 2, u ^ a * (1 - u) ^ m := by
    have key := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
      (f := fun r : ℝ => r ^ 2) (f' := fun r : ℝ => 2 * r)
      (g := fun u : ℝ => u ^ a * (1 - u) ^ m)
      (fun x _ => by simpa using (hasDerivAt_pow 2 x))
      (continuous_const.mul continuous_id).continuousOn
      (continuous_id.pow a |>.mul ((continuous_const.sub continuous_id).pow m))
    simpa only [Function.comp] using key
  simp only [zero_pow two_ne_zero, one_pow] at hsub
  rw [beta_nat] at hsub
  have h2 : (∫ r in (0 : ℝ)..1, r ^ (2 * a + 1) * (1 - r ^ 2) ^ m) =
      (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..1, ((r ^ 2) ^ a * (1 - r ^ 2) ^ m) * (2 * r) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    simp only
    ring
  rw [h2, hsub]
  field_simp

end Beta
section Ball

/-!
Stage 3: the unit ball in `ℂ × ℂ`. Its indicator factors as a disc of radius
`1` in the first coordinate times a disc of radius `√(1−‖ζ₁‖²)` in the
second, so Fubini reduces the ball moments to the disc moments and one
radial Beta integral.
-/

/-- The open unit ball in `ℂ × ℂ`, with the Euclidean (not the sup) norm. -/
def ball : Set (ℂ × ℂ) := {ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < 1}

theorem mem_ball {ζ : ℂ × ℂ} : ζ ∈ ball ↔ ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < 1 := Iff.rfl

theorem measurableSet_ball : MeasurableSet ball := by
  have h : Continuous fun ζ : ℂ × ℂ => ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 := by fun_prop
  exact measurableSet_lt h.measurable measurable_const

theorem norm_fst_le_one_of_mem {ζ : ℂ × ℂ} (h : ζ ∈ ball) : ‖ζ.1‖ ≤ 1 := by
  have h' := mem_ball.1 h
  nlinarith [norm_nonneg ζ.1, sq_nonneg ‖ζ.2‖]

theorem norm_snd_le_one_of_mem {ζ : ℂ × ℂ} (h : ζ ∈ ball) : ‖ζ.2‖ ≤ 1 := by
  have h' := mem_ball.1 h
  nlinarith [norm_nonneg ζ.2, sq_nonneg ‖ζ.1‖]

theorem ball_subset_closedBall : ball ⊆ Metric.closedBall (0 : ℂ × ℂ) 1 := by
  intro ζ hζ
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  exact ⟨norm_fst_le_one_of_mem hζ, norm_snd_le_one_of_mem hζ⟩

theorem volume_ball_lt_top : volume ball < ⊤ :=
  (measure_mono ball_subset_closedBall).trans_lt measure_closedBall_lt_top

/-- A measurable function bounded on the ball is integrable there. -/
theorem integrableOn_ball_of_bounded {f : ℂ × ℂ → ℂ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ ζ ∈ ball, ‖f ζ‖ ≤ M) : IntegrableOn f ball :=
  Measure.integrableOn_of_bounded volume_ball_lt_top.ne hf.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_ball hM)

/-- The integral of the norm over the ball is bounded by the bound times the volume. -/
theorem integral_norm_ball_le {f : ℂ × ℂ → ℂ} {M : ℝ} (hM : ∀ ζ ∈ ball, ‖f ζ‖ ≤ M) :
    (∫ ζ in ball, ‖f ζ‖) ≤ M * volume.real ball := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := ball)
    (f := fun ζ => ‖f ζ‖) volume_ball_lt_top (fun ζ hζ => by rw [norm_norm]; exact hM ζ hζ)
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- The ball indicator as an iterated disc indicator. -/
theorem ball_indicator_eq (g : ℂ × ℂ → ℂ) (ζ₁ ζ₂ : ℂ) :
    ball.indicator g (ζ₁, ζ₂) =
      discWeight 1 ‖ζ₁‖ * (discWeight (Real.sqrt (1 - ‖ζ₁‖ ^ 2)) ‖ζ₂‖ * g (ζ₁, ζ₂)) := by
  by_cases h1 : ‖ζ₁‖ < 1
  · by_cases h2 : ‖ζ₂‖ < Real.sqrt (1 - ‖ζ₁‖ ^ 2)
    · have hmem : (ζ₁, ζ₂) ∈ ball := by
        rw [mem_ball]
        have := (Real.lt_sqrt (norm_nonneg ζ₂)).1 h2
        simp only at this ⊢
        linarith
      simp [indicator_of_mem hmem, discWeight, h1, h2]
    · have hmem : (ζ₁, ζ₂) ∉ ball := by
        intro hmem
        apply h2
        rw [Real.lt_sqrt (norm_nonneg ζ₂)]
        have := mem_ball.1 hmem
        simp only at this
        linarith
      simp [indicator_of_notMem hmem, discWeight, h2]
  · have hmem : (ζ₁, ζ₂) ∉ ball := by
      intro hmem
      exact h1 (lt_of_le_of_ne (norm_fst_le_one_of_mem hmem) (by
        intro heq
        have := mem_ball.1 hmem
        simp only at this
        rw [heq] at this
        nlinarith [sq_nonneg ‖ζ₂‖]))
    simp [indicator_of_notMem hmem, discWeight, h1]

/-- The radial integral against the unit-disc indicator and a further weight. -/
theorem radial_integral_disc_weight (G : ℝ → ℂ) (n : ℕ) :
    (∫ r in Ioi (0 : ℝ), (r : ℂ) * (discWeight 1 r * G r) * (r : ℂ) ^ n) =
      ∫ r in (0 : ℝ)..1, (r : ℂ) ^ (n + 1) * G r := by
  have hfun : (fun r : ℝ => (r : ℂ) * (discWeight 1 r * G r) * (r : ℂ) ^ n) =
      (Iio 1).indicator (fun r : ℝ => (r : ℂ) ^ (n + 1) * G r) := by
    funext r
    by_cases h : r < 1
    · simp [discWeight, h, indicator, pow_succ]
      ring
    · simp [discWeight, h, indicator]
  rw [hfun, setIntegral_indicator measurableSet_Iio,
    show Ioi (0 : ℝ) ∩ Iio 1 = Ioo 0 1 from Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

/-- The ball moments:
`∫_{B²} ζ₁^{a₁} ζ̄₁^{b₁} ζ₂^{a₂} ζ̄₂^{b₂} dV = π² a₁! a₂!/(a₁+a₂+2)!` if `a = b`, else `0`. -/
theorem ball_moment (a₁ b₁ a₂ b₂ : ℕ) :
    (∫ ζ in ball, ζ.1 ^ a₁ * (starRingEnd ℂ ζ.1) ^ b₁ *
        (ζ.2 ^ a₂ * (starRingEnd ℂ ζ.2) ^ b₂)) =
      if a₁ = b₁ ∧ a₂ = b₂ then
        ((π ^ 2 * a₁.factorial * a₂.factorial / (a₁ + a₂ + 2).factorial : ℝ) : ℂ) else 0 := by
  set g : ℂ × ℂ → ℂ := fun ζ =>
    ζ.1 ^ a₁ * (starRingEnd ℂ ζ.1) ^ b₁ * (ζ.2 ^ a₂ * (starRingEnd ℂ ζ.2) ^ b₂) with hg
  have hint : Integrable (ball.indicator g) := by
    rw [integrable_indicator_iff measurableSet_ball]
    refine integrableOn_ball_of_bounded (by fun_prop) (M := 1) ?_
    intro ζ hζ
    have h1 := norm_fst_le_one_of_mem hζ
    have h2 := norm_snd_le_one_of_mem hζ
    simp only [hg, norm_mul, norm_pow, Complex.norm_conj]
    calc ‖ζ.1‖ ^ a₁ * ‖ζ.1‖ ^ b₁ * (‖ζ.2‖ ^ a₂ * ‖ζ.2‖ ^ b₂)
        ≤ 1 ^ a₁ * 1 ^ b₁ * (1 ^ a₂ * 1 ^ b₂) := by gcongr
      _ = 1 := by simp
  set F : ℝ → ℂ := fun r => discWeight 1 r *
    (if a₂ = b₂ then ((π * (1 - r ^ 2) ^ (a₂ + 1) / (a₂ + 1) : ℝ) : ℂ) else 0) with hF
  have hinner : ∀ ζ₁ : ℂ, (∫ ζ₂ : ℂ, ball.indicator g (ζ₁, ζ₂)) =
      F ‖ζ₁‖ * (ζ₁ ^ a₁ * (starRingEnd ℂ ζ₁) ^ b₁) := by
    intro ζ₁
    simp only [ball_indicator_eq]
    have hfun : (fun ζ₂ : ℂ => discWeight 1 ‖ζ₁‖ *
        (discWeight (Real.sqrt (1 - ‖ζ₁‖ ^ 2)) ‖ζ₂‖ * g (ζ₁, ζ₂))) =
        fun ζ₂ => (discWeight 1 ‖ζ₁‖ * (ζ₁ ^ a₁ * (starRingEnd ℂ ζ₁) ^ b₁)) *
          (discWeight (Real.sqrt (1 - ‖ζ₁‖ ^ 2)) ‖ζ₂‖ *
            (ζ₂ ^ a₂ * (starRingEnd ℂ ζ₂) ^ b₂)) := by
      funext ζ₂
      simp only [hg]
      ring
    rw [hfun]
    refine (MeasureTheory.integral_const_mul _ _).trans ?_
    by_cases h1 : ‖ζ₁‖ < 1
    · have hpos : 0 < 1 - ‖ζ₁‖ ^ 2 := by nlinarith [norm_nonneg ζ₁]
      have hd := disc_moment (Real.sqrt_pos.2 hpos) a₂ b₂
      have hR : Real.sqrt (1 - ‖ζ₁‖ ^ 2) ^ (2 * a₂ + 2) = (1 - ‖ζ₁‖ ^ 2) ^ (a₂ + 1) := by
        rw [show 2 * a₂ + 2 = 2 * (a₂ + 1) by ring, pow_mul, Real.sq_sqrt hpos.le]
      rw [hR] at hd
      refine (congrArg (fun x : ℂ =>
        discWeight 1 ‖ζ₁‖ * (ζ₁ ^ a₁ * (starRingEnd ℂ) ζ₁ ^ b₁) * x) hd).trans ?_
      simp only [hF]
      ring
    · simp [hF, discWeight, h1]
  rw [← integral_indicator measurableSet_ball]
  show (∫ ζ, ball.indicator g ζ) = _
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  simp only [hinner]
  rw [integral_radial_monomial, angular_integral]
  simp only [hF]
  rw [radial_integral_disc_weight]
  by_cases h2 : a₂ = b₂
  · subst h2
    by_cases h1 : a₁ = b₁
    · subst h1
      simp only [and_self, if_true, sub_self]
      have hcast : (fun r : ℝ => (r : ℂ) ^ (a₁ + a₁ + 1) *
          ((π * (1 - r ^ 2) ^ (a₂ + 1) / (a₂ + 1) : ℝ) : ℂ)) =
          fun r : ℝ => (((π / (a₂ + 1)) * (r ^ (2 * a₁ + 1) * (1 - r ^ 2) ^ (a₂ + 1)) : ℝ) : ℂ) := by
        funext r
        push_cast
        rw [show 2 * a₁ + 1 = a₁ + a₁ + 1 by ring]
        ring
      rw [hcast, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
        radial_beta]
      have key : (π / (a₂ + 1) : ℝ) * (a₁.factorial * (a₂ + 1).factorial /
          (2 * (a₁ + (a₂ + 1) + 1).factorial)) * (2 * π) =
          π ^ 2 * a₁.factorial * a₂.factorial / (a₁ + a₂ + 2).factorial := by
        rw [Nat.factorial_succ a₂, show a₁ + (a₂ + 1) + 1 = a₁ + a₂ + 2 by ring]
        have h1 : ((a₂ : ℝ) + 1) ≠ 0 := by positivity
        have h2 : ((a₁ + a₂ + 2).factorial : ℝ) ≠ 0 := by positivity
        field_simp
        push_cast
        ring
      exact_mod_cast key
    · have : ((a₁ : ℤ) - b₁ : ℤ) ≠ 0 := by
        intro h
        apply h1
        exact_mod_cast sub_eq_zero.mp h
      simp [this, h1]
  · simp [h2]

end Ball

/-- `integral_const_mul` restated with the concrete complex instances, so that it rewrites. -/
theorem integral_const_mul' {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℂ)
    (f : α → ℂ) : (∫ a, c * f a ∂μ) = c * ∫ a, f a ∂μ :=
  MeasureTheory.integral_const_mul c f

section Pairing

/-!
Stage 4: the pairing moments. With `pair z ζ = ζ̄₁ z₁ + ζ̄₂ z₂` (holomorphic in
`z`, the inner product `⟪ζ, z⟫` of the chart), the binomial expansion of
`pair z ζ ^ k * pair ζ w ^ l` reduces to the ball moments, and only `k = l`
with matching multi-indices survives.
-/

/-- The Hermitian pairing `⟪ζ, z⟫ = ζ̄₁ z₁ + ζ̄₂ z₂` on `ℂ × ℂ`, holomorphic in `z`. -/
def pair (z ζ : ℂ × ℂ) : ℂ := starRingEnd ℂ ζ.1 * z.1 + starRingEnd ℂ ζ.2 * z.2

theorem pair_measurable (z : ℂ × ℂ) : Measurable fun ζ => pair z ζ := by
  unfold pair; fun_prop

theorem pair_measurable' (w : ℂ × ℂ) : Measurable fun ζ => pair ζ w := by
  unfold pair; fun_prop

/-- The Euclidean size of a point of `ℂ × ℂ`. -/
def eucl (z : ℂ × ℂ) : ℝ := Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)

theorem eucl_nonneg (z : ℂ × ℂ) : 0 ≤ eucl z := Real.sqrt_nonneg _

theorem eucl_lt_one_of_mem {z : ℂ × ℂ} (hz : z ∈ ball) : eucl z < 1 := by
  unfold eucl
  rw [Real.sqrt_lt' one_pos, one_pow]
  exact mem_ball.1 hz

/-- Cauchy–Schwarz on the pairing: `‖pair z ζ‖ ≤ eucl z` for `ζ` in the ball. -/
theorem norm_pair_le {z ζ : ℂ × ℂ} (hζ : ζ ∈ ball) : ‖pair z ζ‖ ≤ eucl z := by
  have hb := mem_ball.1 hζ
  have h1 : ‖pair z ζ‖ ≤ ‖ζ.1‖ * ‖z.1‖ + ‖ζ.2‖ * ‖z.2‖ := by
    unfold pair
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  refine h1.trans ?_
  unfold eucl
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have hcs : (‖ζ.1‖ * ‖z.1‖ + ‖ζ.2‖ * ‖z.2‖) ^ 2 ≤
      (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖ζ.1‖ * ‖z.2‖ - ‖ζ.2‖ * ‖z.1‖)]
  have hle : (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤
      1 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hb.le (by positivity)
  linarith

theorem norm_pair_le' {w ζ : ℂ × ℂ} (hζ : ζ ∈ ball) : ‖pair ζ w‖ ≤ eucl w := by
  have hb := mem_ball.1 hζ
  have h1 : ‖pair ζ w‖ ≤ ‖ζ.1‖ * ‖w.1‖ + ‖ζ.2‖ * ‖w.2‖ := by
    unfold pair
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, mul_comm, mul_comm ‖w.2‖]
  refine h1.trans ?_
  unfold eucl
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have hcs : (‖ζ.1‖ * ‖w.1‖ + ‖ζ.2‖ * ‖w.2‖) ^ 2 ≤
      (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2) * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖ζ.1‖ * ‖w.2‖ - ‖ζ.2‖ * ‖w.1‖)]
  have hle : (‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2) * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) ≤
      1 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hb.le (by positivity)
  linarith

/-- One term of the double binomial expansion, as a constant times a ball monomial. -/
theorem pair_term (z w : ℂ × ℂ) (k l j i : ℕ) (ζ : ℂ × ℂ) :
    (starRingEnd ℂ ζ.1 * z.1) ^ j * (starRingEnd ℂ ζ.2 * z.2) ^ (k - j) * (k.choose j : ℂ) *
      ((starRingEnd ℂ w.1 * ζ.1) ^ i * (starRingEnd ℂ w.2 * ζ.2) ^ (l - i) * (l.choose i : ℂ)) =
    ((k.choose j : ℂ) * (l.choose i : ℂ) * z.1 ^ j * z.2 ^ (k - j) *
        (starRingEnd ℂ w.1) ^ i * (starRingEnd ℂ w.2) ^ (l - i)) *
      (ζ.1 ^ i * (starRingEnd ℂ ζ.1) ^ j * (ζ.2 ^ (l - i) * (starRingEnd ℂ ζ.2) ^ (k - j))) := by
  simp only [mul_pow]
  ring

/-- The ball monomials are integrable on the ball. -/
theorem integrableOn_monomial (a₁ b₁ a₂ b₂ : ℕ) :
    IntegrableOn (fun ζ : ℂ × ℂ =>
      ζ.1 ^ a₁ * (starRingEnd ℂ ζ.1) ^ b₁ * (ζ.2 ^ a₂ * (starRingEnd ℂ ζ.2) ^ b₂)) ball := by
  refine integrableOn_ball_of_bounded (by fun_prop) (M := 1) ?_
  intro ζ hζ
  have h1 := norm_fst_le_one_of_mem hζ
  have h2 := norm_snd_le_one_of_mem hζ
  simp only [norm_mul, norm_pow, Complex.norm_conj]
  calc ‖ζ.1‖ ^ a₁ * ‖ζ.1‖ ^ b₁ * (‖ζ.2‖ ^ a₂ * ‖ζ.2‖ ^ b₂)
      ≤ 1 ^ a₁ * 1 ^ b₁ * (1 ^ a₂ * 1 ^ b₂) := by gcongr
    _ = 1 := by simp

/-- The pairing moments:
`∫_{B²} ⟪ζ,z⟫^k ⟪w,ζ⟫^l dV = δ_{kl} · π² k!/(k+2)! · ⟪w,z⟫^k`. -/
theorem pair_moment (z w : ℂ × ℂ) (k l : ℕ) :
    (∫ ζ in ball, pair z ζ ^ k * pair ζ w ^ l) =
      if l = k then ((π ^ 2 * k.factorial / (k + 2).factorial : ℝ) : ℂ) * pair z w ^ k
      else 0 := by
  have hexp : ∀ ζ : ℂ × ℂ, pair z ζ ^ k * pair ζ w ^ l =
      ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (l + 1),
        ((k.choose j : ℂ) * (l.choose i : ℂ) * z.1 ^ j * z.2 ^ (k - j) *
            (starRingEnd ℂ w.1) ^ i * (starRingEnd ℂ w.2) ^ (l - i)) *
          (ζ.1 ^ i * (starRingEnd ℂ ζ.1) ^ j *
            (ζ.2 ^ (l - i) * (starRingEnd ℂ ζ.2) ^ (k - j))) := by
    intro ζ
    unfold pair
    rw [add_pow, add_pow, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    exact pair_term z w k l j i ζ
  simp_rw [hexp]
  rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun i _ =>
    (integrableOn_monomial _ _ _ _).const_mul _]
  simp_rw [integral_finset_sum _ fun i _ => (integrableOn_monomial _ _ _ _).const_mul _]
  simp_rw [integral_const_mul', ball_moment]
  by_cases hlk : l = k
  · subst hlk
    simp only [if_true]
    have hrow : ∀ j ∈ Finset.range (l + 1), (∑ i ∈ Finset.range (l + 1),
        ((l.choose j : ℂ) * (l.choose i : ℂ) * z.1 ^ j * z.2 ^ (l - j) *
            (starRingEnd ℂ w.1) ^ i * (starRingEnd ℂ w.2) ^ (l - i)) *
          (if i = j ∧ l - i = l - j then
            ((π ^ 2 * i.factorial * (l - i).factorial / (i + (l - i) + 2).factorial : ℝ) : ℂ)
          else 0)) =
        ((π ^ 2 * l.factorial / (l + 2).factorial : ℝ) : ℂ) *
          ((starRingEnd ℂ w.1 * z.1) ^ j * (starRingEnd ℂ w.2 * z.2) ^ (l - j) *
            (l.choose j : ℂ)) := by
      intro j hj
      have hj' : j ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [Finset.sum_eq_single j]
      · simp only [and_self, if_true]
        have hfac : ((l.choose j : ℝ) * (l.choose j) * (π ^ 2 * j.factorial * (l - j).factorial /
            (j + (l - j) + 2).factorial)) = π ^ 2 * l.factorial / (l + 2).factorial * l.choose j := by
          rw [show j + (l - j) + 2 = l + 2 by omega]
          have hc := Nat.choose_mul_factorial_mul_factorial hj'
          have hc' : ((l.choose j : ℝ) * j.factorial * (l - j).factorial) = l.factorial := by
            exact_mod_cast hc
          have h2 : ((l + 2).factorial : ℝ) ≠ 0 := by positivity
          field_simp
          rw [← hc']
          ring
        have hfac' : ((l.choose j : ℂ) * (l.choose j) *
            ((π ^ 2 * j.factorial * (l - j).factorial / (j + (l - j) + 2).factorial : ℝ) : ℂ)) =
            ((π ^ 2 * l.factorial / (l + 2).factorial : ℝ) : ℂ) * (l.choose j : ℂ) := by
          exact_mod_cast hfac
        simp only [mul_pow]
        linear_combination (z.1 ^ j * z.2 ^ (l - j) *
          (starRingEnd ℂ w.1) ^ j * (starRingEnd ℂ w.2) ^ (l - j)) * hfac'
      · intro i _ hij
        rw [if_neg (fun h => hij h.1), mul_zero]
      · intro h
        exact absurd hj h
    rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]
    unfold pair
    rw [add_pow]
  · rw [if_neg hlk]
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hi' : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [if_neg, mul_zero]
    rintro ⟨rfl, h⟩
    exact hlk (by omega)

end Pairing

section Series

/-!
Stage 5: the kernel. `K(z,w) = (1 − ⟪w,z⟫)⁻³` expands as `Σ_k C(k+2,2) ⟪w,z⟫^k`
on the ball. Two exchanges of sum and integral (dominated by a geometric
series, since the pairing is bounded by the Euclidean size of the fixed
point) reduce the reproduction integral to the pairing moments.
-/

/-- The ball kernel on `ℂ × ℂ`: `K(z,w) = (1 − ⟪w,z⟫)⁻³`, holomorphic in `z`. -/
def kernel (z w : ℂ × ℂ) : ℂ := ((1 - pair z w)⁻¹) ^ 3

/-- The series coefficients `C(k+2,2)`. -/
def coeff (k : ℕ) : ℂ := ((k + 2).choose 2 : ℕ)

theorem norm_coeff (k : ℕ) : ‖coeff k‖ = ((k + 2).choose 2 : ℝ) := by
  unfold coeff
  exact Complex.norm_natCast _

theorem kernel_hasSum {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k => coeff k * x ^ k) (((1 - x)⁻¹) ^ 3) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one 2 hx
  rw [one_div, ← inv_pow] at h
  exact h

theorem summable_bound {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable fun k : ℕ => ((k + 2).choose 2 : ℝ) * ρ ^ k :=
  (hasSum_choose_mul_geometric_of_norm_lt_one 2
    (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)).summable

theorem kernel_measurable (w : ℂ × ℂ) : Measurable fun ζ => kernel ζ w := by
  unfold kernel pair
  fun_prop

/-- The kernel is bounded on the ball by `(1 − eucl w)⁻³`. -/
theorem norm_kernel_le {w ζ : ℂ × ℂ} (hw : w ∈ ball) (hζ : ζ ∈ ball) :
    ‖kernel ζ w‖ ≤ ((1 - eucl w)⁻¹) ^ 3 := by
  unfold kernel
  rw [norm_pow, norm_inv]
  have hp : ‖pair ζ w‖ ≤ eucl w := norm_pair_le' hζ
  have hw1 : eucl w < 1 := eucl_lt_one_of_mem hw
  have h1 : 1 - eucl w ≤ ‖1 - pair ζ w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (pair ζ w)
    rw [norm_one] at this
    linarith
  have hpos : 0 < 1 - eucl w := by linarith
  gcongr

/-- The inner exchange: expanding `K(ζ,w)` under the integral against `⟪ζ,z⟫^k`. -/
theorem integral_pair_pow_kernel {z w : ℂ × ℂ} (hz : z ∈ ball) (hw : w ∈ ball) (k : ℕ) :
    (∫ ζ in ball, pair z ζ ^ k * kernel ζ w) =
      coeff k * (((π ^ 2 * k.factorial / (k + 2).factorial : ℝ) : ℂ) * pair z w ^ k) := by
  set G : ℕ → ℂ × ℂ → ℂ := fun l ζ => coeff l * (pair z ζ ^ k * pair ζ w ^ l) with hG
  have hz1 := eucl_lt_one_of_mem hz
  have hw1 := eucl_lt_one_of_mem hw
  have hpt : ∀ ζ ∈ ball, pair z ζ ^ k * kernel ζ w = ∑' l, G l ζ := by
    intro ζ hζ
    have hs := kernel_hasSum ((norm_pair_le' hζ).trans_lt hw1)
    rw [show kernel ζ w = ((1 - pair ζ w)⁻¹) ^ 3 from rfl, ← hs.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    simp only [hG]
    ring
  have hint : ∀ l, IntegrableOn (G l) ball := by
    intro l
    refine integrableOn_ball_of_bounded (by simp only [hG]; unfold pair; fun_prop)
      (M := ((l + 2).choose 2 : ℝ)) ?_
    intro ζ hζ
    simp only [hG, norm_mul, norm_pow, norm_coeff]
    have h1 : ‖pair z ζ‖ ^ k ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) ((norm_pair_le hζ).trans hz1.le)
    have h2 : ‖pair ζ w‖ ^ l ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) ((norm_pair_le' hζ).trans hw1.le)
    calc ((l + 2).choose 2 : ℝ) * (‖pair z ζ‖ ^ k * ‖pair ζ w‖ ^ l)
        ≤ ((l + 2).choose 2 : ℝ) * (1 * 1) := by gcongr
      _ = _ := by ring
  have hsum : Summable fun l => ∫ ζ in ball, ‖G l ζ‖ := by
    refine Summable.of_nonneg_of_le (fun l => integral_nonneg fun _ => norm_nonneg _)
      (fun l => ?_) ((summable_bound (eucl_nonneg w) hw1).mul_right (volume.real ball))
    refine (integral_norm_ball_le (M := ((l + 2).choose 2 : ℝ) * eucl w ^ l)
      fun ζ hζ => ?_).trans (le_of_eq rfl)
    simp only [hG, norm_mul, norm_pow, norm_coeff]
    have h1 : ‖pair z ζ‖ ^ k ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) ((norm_pair_le hζ).trans hz1.le)
    have h2 : ‖pair ζ w‖ ^ l ≤ eucl w ^ l :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_pair_le' hζ) l
    calc ((l + 2).choose 2 : ℝ) * (‖pair z ζ‖ ^ k * ‖pair ζ w‖ ^ l)
        ≤ ((l + 2).choose 2 : ℝ) * (1 * eucl w ^ l) := by gcongr
      _ = _ := by ring
  rw [setIntegral_congr_fun measurableSet_ball hpt,
    ← integral_tsum_of_summable_integral_norm hint hsum]
  have hterm : ∀ l, (∫ ζ in ball, G l ζ) =
      if l = k then
        coeff l * (((π ^ 2 * k.factorial / (k + 2).factorial : ℝ) : ℂ) * pair z w ^ k)
      else 0 := by
    intro l
    simp only [hG]
    rw [integral_const_mul', pair_moment]
    split_ifs <;> simp
  simp_rw [hterm]
  exact tsum_ite_eq k _

/-- `C(k+2,2) · k!/(k+2)! = 1/2`: the Bergman constant. -/
theorem coeff_identity (k : ℕ) :
    ((k + 2).choose 2 : ℝ) * (π ^ 2 * k.factorial / (k + 2).factorial) = π ^ 2 / 2 := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ k + 2 by omega)
  rw [show k + 2 - 2 = k by omega, Nat.factorial_two] at hc
  have hc' : ((k + 2).choose 2 : ℝ) * 2 * k.factorial = (k + 2).factorial := by
    exact_mod_cast hc
  have h2 : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← hc']
  ring

/-- **C4 on the ball.** The kernel `K(z,w) = (1 − ⟪w,z⟫)⁻³` reproduces itself under the
raw volume of `B² ⊂ ℂ²`, with the Bergman constant `π²/2`:
`∫_{B²} K(z,ζ) K(ζ,w) dV(ζ) = (π²/2) K(z,w)`. -/
theorem reproduction {z w : ℂ × ℂ} (hz : z ∈ ball) (hw : w ∈ ball) :
    (∫ ζ in ball, kernel z ζ * kernel ζ w) = ((π ^ 2 / 2 : ℝ) : ℂ) * kernel z w := by
  set F : ℕ → ℂ × ℂ → ℂ := fun k ζ => coeff k * (pair z ζ ^ k * kernel ζ w) with hF
  have hz1 := eucl_lt_one_of_mem hz
  have hw1 := eucl_lt_one_of_mem hw
  set Mw : ℝ := ((1 - eucl w)⁻¹) ^ 3 with hMw
  have hpt : ∀ ζ ∈ ball, kernel z ζ * kernel ζ w = ∑' k, F k ζ := by
    intro ζ hζ
    have hs := kernel_hasSum ((norm_pair_le hζ).trans_lt hz1)
    rw [show kernel z ζ = ((1 - pair z ζ)⁻¹) ^ 3 from rfl, ← hs.tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    simp only [hF]
    ring
  have hint : ∀ k, IntegrableOn (F k) ball := by
    intro k
    refine integrableOn_ball_of_bounded
      (by simp only [hF]; unfold kernel pair; fun_prop)
      (M := ((k + 2).choose 2 : ℝ) * Mw) ?_
    intro ζ hζ
    simp only [hF, norm_mul, norm_pow, norm_coeff]
    have h1 : ‖pair z ζ‖ ^ k ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) ((norm_pair_le hζ).trans hz1.le)
    have h2 : ‖kernel ζ w‖ ≤ Mw := norm_kernel_le hw hζ
    calc ((k + 2).choose 2 : ℝ) * (‖pair z ζ‖ ^ k * ‖kernel ζ w‖)
        ≤ ((k + 2).choose 2 : ℝ) * (1 * Mw) := by gcongr
      _ = _ := by ring
  have hsum : Summable fun k => ∫ ζ in ball, ‖F k ζ‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) ((summable_bound (eucl_nonneg z) hz1).mul_right (Mw * volume.real ball))
    refine (integral_norm_ball_le (M := ((k + 2).choose 2 : ℝ) * eucl z ^ k * Mw)
      fun ζ hζ => ?_).trans (le_of_eq (by ring))
    simp only [hF, norm_mul, norm_pow, norm_coeff]
    have h1 : ‖pair z ζ‖ ^ k ≤ eucl z ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_pair_le hζ) k
    have h2 : ‖kernel ζ w‖ ≤ Mw := norm_kernel_le hw hζ
    have h3 : 0 ≤ eucl z ^ k := pow_nonneg (eucl_nonneg z) k
    calc ((k + 2).choose 2 : ℝ) * (‖pair z ζ‖ ^ k * ‖kernel ζ w‖)
        ≤ ((k + 2).choose 2 : ℝ) * (eucl z ^ k * Mw) := by gcongr
      _ = _ := by ring
  rw [setIntegral_congr_fun measurableSet_ball hpt,
    ← integral_tsum_of_summable_integral_norm hint hsum]
  have hterm : ∀ k, (∫ ζ in ball, F k ζ) =
      ((π ^ 2 / 2 : ℝ) : ℂ) * (coeff k * pair z w ^ k) := by
    intro k
    simp only [hF]
    rw [integral_const_mul', integral_pair_pow_kernel hz hw k]
    have hc : coeff k * ((π ^ 2 * k.factorial / (k + 2).factorial : ℝ) : ℂ) =
        ((π ^ 2 / 2 : ℝ) : ℂ) := by
      unfold coeff
      exact_mod_cast coeff_identity k
    linear_combination (coeff k * pair z w ^ k) * hc
  simp_rw [hterm]
  rw [tsum_mul_left, (kernel_hasSum ((norm_pair_le hw).trans_lt hz1)).tsum_eq]
  rfl

end Series

end Drk.FPL.BallReproduction
