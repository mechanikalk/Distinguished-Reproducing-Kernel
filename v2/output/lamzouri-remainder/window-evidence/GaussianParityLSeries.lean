import GaussianPrimePowerTail
import RamifiedGaussianWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
open ArithmeticFunction

namespace CompactDualSpectrum

private theorem lseries_double_coeff {f : ℕ → ℂ} {s a : ℂ} (hf : LSeriesHasSum f s a) :
    LSeriesHasSum (fun n ↦ if Even n then 2*f (n/2) else 0) s ((2/(2:ℂ)^s)*a) := by
  let g := fun n : ℕ ↦ if Even n then 2*f (n/2) else 0
  change HasSum (LSeries.term g s) _
  rw [← add_zero ((2/(2:ℂ)^s)*a)]
  apply HasSum.even_add_odd
  · refine (HasSum.mul_left (2/(2:ℂ)^s) hf).congr_fun ?_
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero (mul_ne_zero (by decide : (2:ℕ)≠0) hn),
        LSeries.term_of_ne_zero hn]
      simp only [g, even_two_mul, if_true, Nat.mul_div_cancel_left _ (by decide : 0<2),
        Nat.cast_mul, Nat.cast_ofNat]
      rw [show ((2:ℂ)*(n:ℂ))^s = (2:ℂ)^s*(n:ℂ)^s by exact Complex.natCast_mul_natCast_cpow 2 n s, div_mul_eq_div_div]
      ring
  · refine (hasSum_zero (α := ℂ) (β := ℕ)).congr_fun ?_
    intro n
    have h : ¬ Even (2*n+1) := by rw [Nat.even_iff]; omega
    simp [g, h]

private theorem lseries_norm_two_atom (s c : ℂ) :
    LSeriesHasSum (fun n ↦ if n=2 then c else 0) s (c / (2:ℂ)^s) := by
  refine (hasSum_ite_eq (2:ℕ) (c / (2:ℂ)^s)).congr_fun ?_
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn]
    split_ifs with he
    · subst n; simp
    · simp

/-- The inverse ideal coefficients applied to the actual parity-signed logarithmic
lattice have absolutely convergent Dirichlet series given by the derivative
of the ramified Gaussian product divided by the original product. -/
theorem gaussianParityLog_LSeriesHasSum {s : ℂ} (hs : 1 < s.re) :
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    let Z := fun z ↦ riemannZeta z * χ.LFunction z
    LSeriesHasSum (fun n ↦ ((gaussianInverseCoeff * gaussianParityLog) n : ℂ)) s
      (-deriv (fun z ↦ ((2:ℂ)^(1-z)-1)*Z z) s / Z s) := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let Z := fun z ↦ riemannZeta z * χ.LFunction z
  let f := fun n ↦ (gaussianMangoldt n : ℂ)
  let d := fun n : ℕ ↦ if Even n then 2 * f (n/2) else 0
  let atom := fun n : ℕ ↦ if n=2 then 2*(Real.log 2 : ℂ) else 0
  have hf : LSeriesSummable f s := gaussianMangoldt_LSeriesSummable hs
  have hcoef : (fun n ↦ ((gaussianInverseCoeff * gaussianParityLog) n : ℂ)) = d - f + atom := by
    funext n
    rw [gaussianInverseCoeff_mul_parityLog]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Pi.add_apply, Pi.sub_apply, d, atom, f,
      gaussianMangoldt]
    split_ifs <;> push_cast <;> ring
  have hseries := ((lseries_double_coeff hf.LSeriesHasSum).sub hf.LSeriesHasSum).add
    (lseries_norm_two_atom s (2*(Real.log 2 : ℂ)))
  change LSeriesHasSum _ s (-deriv (fun z ↦ ((2:ℂ)^(1-z)-1)*Z z) s / Z s)
  rw [hcoef]
  convert hseries using 1
  change -deriv (fun z ↦ ((2:ℂ)^(1-z)-1)*Z z) s / Z s =
    2 / (2:ℂ)^s * LSeries f s - LSeries f s + 2*(Real.log 2 : ℂ)/(2:ℂ)^s
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hZ : Z s ≠ 0 := by
    apply mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hs)
    rw [χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_ne_zero_of_one_lt_re hs
  have hZd : DifferentiableAt ℂ Z s :=
    (differentiableAt_riemannZeta hs1).mul (χ.differentiableAt_LFunction s (Or.inl hs1))
  have hZseries : LSeries f s = -deriv Z s / Z s := gaussianMangoldt_LSeries_eq_neg_logDeriv hs
  have hm : HasDerivAt (fun z : ℂ ↦ (2:ℂ)^(1-z)-1)
      (((2:ℂ)^(1-s) * Complex.log 2)*(-1)) s := by
    simpa using ((((hasDerivAt_id s).const_sub 1).const_cpow (c := (2:ℂ))
      (Or.inl (by norm_num))).sub_const 1)
  have hp := hm.mul hZd.hasDerivAt
  change HasDerivAt (fun z ↦ ((2:ℂ)^(1-z)-1)*Z z) _ s at hp
  rw [hp.deriv, hZseries, Complex.cpow_sub _ _ (by norm_num : (2:ℂ)≠0),
    Complex.cpow_one, Complex.ofReal_log (by norm_num : (0:ℝ)≤2)]
  push_cast
  field_simp [hZ, show (2:ℂ)^s ≠ 0 by simp]
  ring

end CompactDualSpectrum

#print axioms CompactDualSpectrum.gaussianParityLog_LSeriesHasSum
