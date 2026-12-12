import Drk.Papers.NoFreeParameters.ProjectiveKernelTransport

noncomputable section

open Matrix Drk.FPL.KernelJetCarrier Drk.FPL.ProjectiveKernelTransport

-- Public bridge statements, checked for their complete axiom profile.
#print axioms homogeneous_output
#print axioms base_transform
#print axioms kernel_transform
#print axioms kernel_covariance
#print axioms chartPullback_section
#print axioms stabilizer_denominator
#print axioms stabilizer_projective
#print axioms stabilizer_chartPullback
#print axioms stabilizer_factor_is_character
#print axioms preservesForm_mul
#print axioms denominator_mul
#print axioms projective_mul
#print axioms sectionMultiplier_mul
#print axioms chartPullback_mul

private abbrev OneCarrier := Fin 1 ⊕ Fin 1

-- These move the distinguished line, so they exercise the full affine
-- denominator rather than merely the origin stabilizer.
private def swapCarrier : Matrix OneCarrier OneCarrier ℂ :=
  Matrix.fromBlocks 0 1 1 0

private def boostCarrier : Matrix OneCarrier OneCarrier ℂ :=
  Matrix.fromBlocks (fun _ _ => 5/3) (fun _ _ => 4/3)
    (fun _ _ => 4/3) (fun _ _ => 5/3)

private theorem swap_preserves : PreservesForm true swapCarrier := by
  intro x y
  simp [carrierForm, overlap, swapCarrier, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type]
  ring

private theorem boost_preserves : PreservesForm false boostCarrier := by
  intro x y
  simp [carrierForm, overlap, boostCarrier, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type]
  ring

-- The chart factors are nonconstant and are calculated from the matrix.
example (z : Fin 1 → ℂ) : denominator swapCarrier z = z 0 := by
  simp [denominator, swapCarrier, embed, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type]

example (z : Fin 1 → ℂ) : projective swapCarrier z 0 = (z 0)⁻¹ := by
  simp [projective, denominator, swapCarrier, embed, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type]

-- For the compact chart, zero kernel values require no extra exclusion.
example (z w : Fin 1 → ℂ) (hz : denominator swapCarrier z ≠ 0)
    (hw : denominator swapCarrier w ≠ 0) :
    kernel true 2 (projective swapCarrier z) (projective swapCarrier w) =
      chartFactor true 2 (denominator swapCarrier z) *
        star (chartFactor true 2 (denominator swapCarrier w)) * kernel true 2 z w :=
  kernel_transform true 2 swapCarrier swap_preserves z w hz hw

-- A genuine ball motion changes the local scalar representative while its
-- calculated section factors retain exact intrinsic kernel covariance.
example : projective boostCarrier (0 : Fin 1 → ℂ) 0 = 4/5 := by
  norm_num [projective, denominator, boostCarrier, embed, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type]

example :
    sectionMultiplier false 2 (denominator boostCarrier (0 : Fin 1 → ℂ)) *
        star (sectionMultiplier false 2 (denominator boostCarrier (0 : Fin 1 → ℂ))) *
        kernel false 2 (projective boostCarrier 0) (projective boostCarrier 0) = 1 := by
  have hd : denominator boostCarrier (0 : Fin 1 → ℂ) ≠ 0 := by
    norm_num [denominator, boostCarrier, embed, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type]
  simpa using kernel_covariance false 2 boostCarrier boost_preserves 0 0 hd hd

-- The determinant-degree identity is general n+1, without an n=2 premise.
example {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (lam : ℂ)
    (hdet : (Drk.FPL.IntrinsicDeterminantLine.carrier A lam).det = 1) :
    chartFactor true (Fintype.card n + 1) lam =
      Drk.FPL.IntrinsicDeterminantLine.character A lam := by
  simpa [Drk.FPL.IntrinsicDeterminantLine.signedCharacter] using
    stabilizer_factor_is_character true A lam hdet

-- The weighted pullback retains its fiber multiplier at the stabilizer.
example (compact : Bool) (A : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ)
    (f : (Fin 2 → ℂ) → ℂ) :
    chartPullback compact 3 (Drk.FPL.IntrinsicDeterminantLine.carrier A lam) f =
      Drk.FPL.KernelSectionTransport.weightedAction (sectionMultiplier compact 3 lam)
        (Drk.FPL.IntrinsicDeterminantLine.tangent A lam).conjTranspose f :=
  stabilizer_chartPullback compact 3 A lam f
