import PrimeWindowMellin
import GaussianPrimePowerTail

open Set Complex ArithmeticFunction
noncomputable section
namespace CompactDualSpectrum

/-- The Mellin transform of the dyadic difference of the actual Gaussian
von Mangoldt sum against a compact positive-radius window. -/
theorem gaussian_dyadic_window_mellin (W : ℝ → ℂ) {a b : ℝ} (ha : 0 < a)
    (hW : ContinuousOn W (Icc a b)) (hsupp : Function.support W ⊆ Icc a b)
    {s : ℂ} (hs : 1 < s.re) :
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    let S := normWindowSum (fun n ↦ (gaussianMangoldt n : ℂ)) W
    mellin (fun x ↦ 2 * S x - S (2*x)) (-s) =
      ((2:ℂ) - (2:ℂ)^s) * mellin W s *
        (-deriv (fun z ↦ riemannZeta z * DirichletCharacter.LFunction χ z) s /
          (riemannZeta s * DirichletCharacter.LFunction χ s)) := by
  apply (mellin_dyadic_normWindowSum (fun n ↦ (gaussianMangoldt n : ℂ))
    (by simp [gaussianMangoldt]) W ha hW hsupp s (gaussianMangoldt_LSeriesSummable hs)).trans
  rw [gaussianMangoldt_LSeries_eq_neg_logDeriv hs]

end CompactDualSpectrum
#print axioms CompactDualSpectrum.gaussian_dyadic_window_mellin
