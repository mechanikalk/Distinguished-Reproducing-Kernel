import TwoSidedClosure

namespace CompactDualSpectrum

/-- The noncompact Hermitian form in the manuscript's reciprocal basis. -/
def reciprocalHermitianForm : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 0, 0; 0, 0, 1]

/-- The packet preserves the indefinite form and determinant at every parameter. -/
theorem arithmeticPacketFrame_preserves_reciprocal_form (s : ℂ) (t : ℝ) :
    (arithmeticPacketFrame s t).conjTranspose * reciprocalHermitianForm *
        arithmeticPacketFrame s t = reciprocalHermitianForm ∧
      (arithmeticPacketFrame s t).det = 1 := by
  refine ⟨?_, arithmeticPacketFrame_det_one s t⟩
  rw [arithmeticPacketFrame_from_response_jet, kernelScaleOrbit_constant]
  let c := Complex.exp ((s - 1 / 2) * (t : ℂ))
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  change (Matrix.diagonal ![c, (star c)⁻¹, star c / c]).conjTranspose *
    reciprocalHermitianForm * Matrix.diagonal ![c, (star c)⁻¹, star c / c] = _
  ext i j
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [reciprocalHermitianForm, hc, mul_comm]

/-- Both geometric invariants persist along the entire iterated orbit. -/
theorem arithmeticPacketFrame_pow_preserves_reciprocal_form (s : ℂ) (t : ℝ) (n : ℕ) :
    ((arithmeticPacketFrame s t) ^ n).conjTranspose * reciprocalHermitianForm *
        (arithmeticPacketFrame s t) ^ n = reciprocalHermitianForm ∧
      ((arithmeticPacketFrame s t) ^ n).det = 1 := by
  obtain ⟨hform, hdet⟩ := arithmeticPacketFrame_preserves_reciprocal_form s t
  refine ⟨?_, by simp [Matrix.det_pow, hdet]⟩
  induction n with
  | zero => simp
  | succ n ih =>
    let W := arithmeticPacketFrame s t
    calc
      _ = W.conjTranspose * ((W ^ n).conjTranspose * reciprocalHermitianForm * W ^ n) * W := by
        simp only [W, pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = reciprocalHermitianForm := by rw [ih]; exact hform

/-- In the open strip, even all of the noncompact form and determinant
identities allow an unbounded normalized response orbit. This is a test of
the geometric identities, with no zeta-zero hypothesis on the parameter. -/
theorem reciprocal_form_allows_unbounded_response :
    ∃ s ∈ criticalStrip,
      (∀ (t : ℝ) (n : ℕ), ((arithmeticPacketFrame s t) ^ n).conjTranspose *
          reciprocalHermitianForm * (arithmeticPacketFrame s t) ^ n = reciprocalHermitianForm ∧
        ((arithmeticPacketFrame s t) ^ n).det = 1) ∧
      ∀ F : PowerSeries ℂ, PowerSeries.coeff 0 F = 1 → ∀ B : ℝ, ∃ n : ℕ, B <
        (PowerSeries.coeff 0 ((twoSidedStep s 1)^[n] F)).re := by
  refine ⟨3 / 4 + Complex.I, by norm_num [criticalStrip],
    arithmeticPacketFrame_pow_preserves_reciprocal_form _, ?_⟩
  intro F hF B
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B
    (show 1 < Real.exp (1 / 2) by rw [Real.one_lt_exp_iff]; norm_num)
  use n
  rw [twoSidedStep_iterate, scaleCharacter_normSq]
  simp only [map_smul, smul_eq_mul, hF, mul_one, Complex.ofReal_re]
  rw [show 2 * (3 / 4 + Complex.I).re - 1 = 1 / 2 by norm_num]
  exact hn

end CompactDualSpectrum

#print axioms CompactDualSpectrum.arithmeticPacketFrame_preserves_reciprocal_form
#print axioms CompactDualSpectrum.arithmeticPacketFrame_pow_preserves_reciprocal_form
#print axioms CompactDualSpectrum.reciprocal_form_allows_unbounded_response
