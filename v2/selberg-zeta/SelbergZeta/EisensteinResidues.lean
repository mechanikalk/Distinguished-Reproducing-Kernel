import SelbergZeta.EisensteinRows
import SelbergZeta.EisensteinCuspKernel
import SelbergZeta.CoprimeResidues
import SelbergZeta.IntegerPeriodization

/-! Each positive primitive row unfolds into the coprime residue classes.
The resulting integral and its absolute bound use the actual totient count. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Set Matrix

namespace SelbergZeta

def eisensteinResidueRow (s : ℂ) (c : ℕ+) (y x : ℝ) : ℂ :=
  (c : ℂ) ^ (-(2 * s)) * ∑' a : CoprimeResidue c,
    integerPeriodization (eisensteinCuspKernel s y) (a.1.val / (c : ℝ)) x

theorem eisenstein_row_eq_residues {s : ℂ} (hs : 1 < s.re)
    (c : ℕ+) (x y : ℝ) (hy : 0 < y) :
    (∑' d : ℤ, primitiveEisensteinRow s (c : ℤ) d (cuspPoint x y hy)) =
      eisensteinResidueRow s c y x := by
  classical
  let z := cuspPoint x y hy
  let f : ℤ → ℂ := fun d ↦ modularEisensteinSummand s ![(c : ℤ), d] z
  have hf : Summable f :=
    (summable_norm_modularEisensteinSummand hs z).of_norm.comp_injective
      (i := fun d : ℤ ↦ ![(c : ℤ), d]) (by
      intro d e h
      simpa using congrFun h 1)
  have hsub := tsum_subtype {d : ℤ | IsCoprime (c : ℤ) d} f
  have he : (∑' d : ℤ, primitiveEisensteinRow s (c : ℤ) d z) =
      ∑' d : {d : ℤ // IsCoprime (c : ℤ) d}, f d.1 := by
    simpa [primitiveEisensteinRow, Set.indicator, f] using hsub.symm
  rw [he, tsum_coprime_eq_residues]
  have hres := (hf.subtype (fun d ↦ IsCoprime (c : ℤ) d)).comp_injective
    (coprimeResidueEquiv (c : ℕ)).injective
  change Summable (fun p : ℤ × CoprimeResidue c ↦ f (p.1 * c + p.2.1.val)) at hres
  rw [hres.tsum_prod, ← hres.tsum_comm]
  unfold eisensteinResidueRow
  rw [← tsum_mul_left]
  apply tsum_congr
  intro a
  rw [integerPeriodization, ← tsum_mul_left]
  apply tsum_congr
  intro q
  dsimp only [f, z]
  rw [modularEisensteinSummand_cusp s (by exact_mod_cast c.pos)]
  congr 2
  push_cast
  field_simp
  ring

theorem integrableOn_eisensteinResidueRow {s : ℂ} (hs : 1 < s.re)
    (c : ℕ+) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (eisensteinResidueRow s c y) (Ioc 0 1) := by
  have hf := integrable_eisensteinCuspKernel (by linarith : 1 / 2 < s.re) hy
  exact (integrable_series_of_norm_integrals (volume.restrict (Ioc 0 1))
    (fun a : CoprimeResidue c ↦ integerPeriodization (eisensteinCuspKernel s y)
      (a.1.val / (c : ℝ)))
    (fun _ ↦ integrableOn_integerPeriodization hf _) (Summable.of_finite)).const_mul _

theorem integral_eisensteinResidueRow {s : ℂ} (hs : 1 < s.re)
    (c : ℕ+) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ioc (0 : ℝ) 1, eisensteinResidueRow s c y x) =
      (c : ℂ) ^ (-(2 * s)) * ((c : ℕ).totient : ℂ) *
        (∫ x : ℝ, eisensteinCuspKernel s y x) := by
  have hf := integrable_eisensteinCuspKernel (by linarith : 1 / 2 < s.re) hy
  unfold eisensteinResidueRow
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm
    (fun a : CoprimeResidue c ↦ integrableOn_integerPeriodization hf
      (a.1.val / (c : ℝ))) (Summable.of_finite)]
  simp only [integral_integerPeriodization hf, tsum_fintype, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, card_coprimeResidue]
  ring

theorem integral_norm_eisensteinResidueRow_le {s : ℂ} (hs : 1 < s.re)
    (c : ℕ+) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ioc (0 : ℝ) 1, ‖eisensteinResidueRow s c y x‖) ≤
      ‖(c : ℂ) ^ (-(2 * s))‖ * (c : ℕ).totient *
        (∫ x : ℝ, ‖eisensteinCuspKernel s y x‖) := by
  have hf := integrable_eisensteinCuspKernel (by linarith : 1 / 2 < s.re) hy
  unfold eisensteinResidueRow
  simp_rw [norm_mul]
  rw [integral_const_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∑' a : CoprimeResidue c, ∫ x in Ioc (0 : ℝ) 1,
        ‖integerPeriodization (eisensteinCuspKernel s y) (a.1.val / (c : ℝ)) x‖ :=
      integral_norm_series_le _ _ (fun _ ↦ integrableOn_integerPeriodization hf _)
        (Summable.of_finite)
    _ ≤ ∑' _a : CoprimeResidue c, ∫ x : ℝ, ‖eisensteinCuspKernel s y x‖ :=
      (Summable.of_finite).tsum_le_tsum
        (fun _ ↦ integral_norm_integerPeriodization_le hf _) (Summable.of_finite)
    _ = _ := by simp [← Nat.card_eq_fintype_card, card_coprimeResidue]

end SelbergZeta
