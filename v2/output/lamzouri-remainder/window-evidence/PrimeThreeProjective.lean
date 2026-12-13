import PrimeThreeFourier

/-!
# A projective Fourier encoding of three rational responses

The initial homogeneous coordinate one fixes the projective scale before
the invertible Fourier transformation. All outputs are exact elements of
the third cyclotomic field, including the coordinates of the identity.
-/

namespace CompactDualSpectrum.Three

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Direct

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

private noncomputable def liftVector (P : P256.E.Point) : Fin 3 → ℂ :=
  let (a, b, c) := coordinates (raw P)
  ![1, (a : ℂ) + ω * c, ω * b]

noncomputable def projectiveVector (P : P256.E.Point) : Fin 3 → ℂ :=
  fourier (liftVector P)

/-- Each output pair represents the exact complex number r + sω. -/
def projectivePairs (p : Input) : Fin 3 → ℚ × ℚ :=
  let (a, b, c) := coordinates p
  ![(1 + a, c + b), (1 + b - c, a - c), (1 + c - a - b, -a - b)]

private theorem finalEntry {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

theorem projective_exact (P : P256.E.Point) (j : Fin 3) :
    projectiveVector P j = ((projectivePairs (raw P) j).1 : ℂ) +
      ((projectivePairs (raw P) j).2 : ℂ) * ω := by
  generalize hx : coordinates (raw P) = q
  obtain ⟨a, b, c⟩ := q
  fin_cases j <;> simp [projectiveVector, fourier, liftVector, projectivePairs, finalEntry, hx]
  · ring
  · linear_combination (c : ℂ) * omega_sum + (b : ℂ) * omega_primitive.pow_eq_one
  · linear_combination ((a : ℂ) + b) * omega_sum + (c : ℂ) * omega_primitive.pow_eq_one

theorem projective_mem (P : P256.E.Point) (j : Fin 3) : projectiveVector P j ∈ H := by
  rw [projective_exact]
  exact H.add_mem (by simp) (H.mul_mem (by simp) omega_mem)

theorem projective_zero : projectiveVector 0 = ![1, 1, 1] := by
  funext j
  rw [projective_exact]
  fin_cases j <;> simp [projectivePairs, raw, checked_examples.2.2.2, finalEntry]

theorem projective_nonzero (P : P256.E.Point) : projectiveVector P ≠ 0 := by
  intro h
  have he := fourier_injective (show fourier (liftVector P) = fourier 0 by rw [map_zero]; exact h)
  exact one_ne_zero (show (1 : ℂ) = 0 from congrFun he 0)

theorem projective_separates (P Q : P256.E.Point) (s : ℂ) (_hs : s ≠ 0)
    (he : projectiveVector P = s • projectiveVector Q) : P = Q := by
  rw [projectiveVector, projectiveVector, ← map_smul] at he
  have h := fourier_injective he
  have hs : (1 : ℂ) = s * 1 := congrFun h 0
  rw [mul_one] at hs
  rw [← hs, one_smul] at h
  apply tag_injective 3
  exact mul_left_cancel₀ (omega_primitive.ne_zero (by decide)) (congrFun h 2)

/-- The encoding as a point of the complex projective plane. -/
noncomputable def projectivePoint (P : P256.E.Point) : Plane.CP2 :=
  Projectivization.mk ℂ (projectiveVector P) (projective_nonzero P)

theorem projective_injective : Function.Injective projectivePoint := by
  intro P Q he
  obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp he
  exact projective_separates P Q s s.ne_zero hs.symm

def projectiveWitnesses : Fin 3 → P256.E.Point := ![0, atZero, -atZero]

/-- The identity and two opposite points above x = 0 yield independent triples. -/
theorem projective_independent :
    LinearIndependent ℂ (projectiveVector ∘ projectiveWitnesses) := by
  have hi : LinearIndependent ℂ (liftVector ∘ projectiveWitnesses) := by
    let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (liftVector ∘ projectiveWitnesses)
    have hM : M.det = 2 := by
      obtain ⟨hp, hn, _, he⟩ := checked_examples
      have hzero : coordinates (raw (0 : P256.E.Point)) = (0, 0, 0) := he
      rw [Matrix.det_fin_three]
      norm_num [M, projectiveWitnesses, liftVector, finalEntry, hp, hn, hzero]
      linear_combination -2 * omega_sum
    exact Matrix.linearIndependent_rows_of_det_ne_zero (show M.det ≠ 0 by rw [hM]; norm_num)
  exact hi.map' fourier (LinearMap.ker_eq_bot.mpr fourier_injective)

theorem projective_spans : Submodule.span ℂ (Set.range projectiveVector) = ⊤ := by
  have h := projective_independent.span_eq_top_of_card_eq_finrank (by simp)
  apply top_unique
  rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨projectiveWitnesses i, rfl⟩

/-- All three entries in this representative are simultaneously nonreal. -/
theorem projective_nonreal (j : Fin 3) :
    (projectiveVector Examples.sample j).im ≠ 0 := by
  have hw : ω.im ≠ 0 := by
    intro h
    apply nonreal_example
    rw [negative_example]
    simp [Complex.mul_im, h]
  have hs : (projectivePairs (raw Examples.sample) j).2 ≠ 0 := by
    fin_cases j <;> norm_num [projectivePairs, checked_examples.2.2.1, finalEntry]
  rw [projective_exact]
  simp only [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ratCast_re,
    zero_mul, add_zero, zero_add]
  exact mul_ne_zero (Rat.cast_ne_zero.mpr hs) hw

/-- Conjugate a linear transformation by the exact three-mode Fourier map. -/
noncomputable def inFourierBasis (T : Module.End ℂ (Fin 3 → ℂ)) :
    Module.End ℂ (Fin 3 → ℂ) :=
  let e := LinearEquiv.ofInjectiveEndo fourier fourier_injective
  fourier.comp (T.comp e.symm.toLinearMap)

theorem inFourierBasis_apply (T : Module.End ℂ (Fin 3 → ℂ)) (v : Fin 3 → ℂ) :
    inFourierBasis T (fourier v) = fourier (T v) := by
  let e := LinearEquiv.ofInjectiveEndo fourier fourier_injective
  change fourier (T (e.symm (e v))) = _
  rw [e.symm_apply_apply]

theorem complex_neg (P : P256.E.Point) :
    complexVector (-P) = inFourierBasis signFlip (complexVector P) := by
  rw [complexVector, complexVector, vector_neg, inFourierBasis_apply]

noncomputable def lastFlip : Module.End ℂ (Fin 3 → ℂ) where
  toFun X := ![X 0, X 1, -X 2]
  map_add' X Y := by funext i; fin_cases i <;> simp [add_comm]
  map_smul' c X := by funext i; fin_cases i <;> simp

theorem projective_neg (P : P256.E.Point) :
    projectiveVector (-P) = inFourierBasis lastFlip (projectiveVector P) := by
  rw [projectiveVector, projectiveVector, inFourierBasis_apply]
  apply congrArg fourier
  funext j
  fin_cases j <;> simp [lastFlip, finalEntry, liftVector, coordinates, unsigned_neg, signed_neg]

#eval List.ofFn (projectivePairs none)
#eval List.ofFn (projectivePairs (some (8, Examples.ordinate)))

#print axioms complex_neg
#print axioms projective_neg
#print axioms projective_exact
#print axioms projective_mem
#print axioms projective_zero
#print axioms projective_nonzero
#print axioms projective_separates
#print axioms projective_injective
#print axioms projective_independent
#print axioms projective_spans
#print axioms projective_nonreal

end CompactDualSpectrum.Three

