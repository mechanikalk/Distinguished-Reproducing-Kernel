import Drk.Papers.NoFreeParameters.SameMeasureProjectionCoefficients

/-! Literal full real 4x4 operator kernels on a one-point measured space.
The two rank-two sectors jointly occupy all four value coordinates. -/

noncomputable section
open MeasureTheory Drk.FPL Drk.FPL.SameMeasureProjectionCoefficients
open scoped BigOperators

private def projector (k : Fin 2) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i => if i.val / 2 = k.val then 1 else 0)

private def sector (k : Fin 2) : Kernel Unit (Fin 4) := fun _ _ => projector k

private theorem projector_product (k l : Fin 2) :
    projector k * projector l = if k = l then projector k else 0 := by
  simp only [projector, Matrix.diagonal_mul_diagonal]
  fin_cases k <;> fin_cases l <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.diagonal]

private theorem sector_integrable (k : Fin 2) (_hk : k ∈ (Finset.univ : Finset (Fin 2)))
    (l : Fin 2) (_hl : l ∈ (Finset.univ : Finset (Fin 2)))
    (x y : Unit) (i j : Fin 4) :
    Integrable (fun z => (sector k x z * sector l z y) i j) (Measure.dirac ()) := by
  change Integrable (fun _ : Unit => (projector k * projector l) i j) (Measure.dirac ())
  exact integrable_const _

private theorem sector_orthogonal (k : Fin 2) (_hk : k ∈ (Finset.univ : Finset (Fin 2)))
    (l : Fin 2) (_hl : l ∈ (Finset.univ : Finset (Fin 2))) :
    convolution (Measure.dirac ()) (sector k) (sector l) =
      if k = l then sector k else 0 := by
  ext x y i j
  by_cases h : k = l <;>
    simp [convolution, sector, projector_product, h]

private theorem sector_nonzero (k : Fin 2) (_hk : k ∈ (Finset.univ : Finset (Fin 2))) :
    ∃ x y i j, sector k x y i j ≠ 0 := by
  fin_cases k
  · exact ⟨(), (), 0, 0, by norm_num [sector, projector]⟩
  · exact ⟨(), (), 2, 2, by change (1 : ℝ) ≠ 0; norm_num⟩

-- Actual matrix products and actual Dirac integration multiply arbitrary coefficients.
example (a b : Fin 2 → ℝ) :
    convolution (Measure.dirac ()) (combination Finset.univ sector a)
      (combination Finset.univ sector b) =
      combination Finset.univ sector (fun k => a k * b k) :=
  convolution_combinations _ _ _ sector_integrable sector_orthogonal a b

-- Together the two concrete sectors exhaust the full real four-dimensional value space.
example : combination Finset.univ sector (fun _ => 1) () () = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [combination, sector, projector, Fin.sum_univ_two]

-- The full four-dimensional real value model derives0/1; it is not a complex-line test.
example (a : Fin 2 → ℝ)
    (hr : convolution (Measure.dirac ()) (combination Finset.univ sector a)
      (combination Finset.univ sector a) = combination Finset.univ sector a) :
    (a 0 = 0 ∨ a 0 = 1) ∧ (a 1 = 0 ∨ a 1 = 1) := by
  have h := coefficients_zero_or_one _ _ _ sector_integrable sector_orthogonal
    sector_nonzero a hr
  exact ⟨h 0 (by simp), h 1 (by simp)⟩

-- The arbitrary convex weights which give average3 do not reproduce under THIS measure.
example : convolution (Measure.dirac ())
      (combination Finset.univ sector ![(3/5 : ℝ), 2/5])
      (combination Finset.univ sector ![(3/5 : ℝ), 2/5]) ≠
      combination Finset.univ sector ![(3/5 : ℝ), 2/5] := by
  intro hr
  have h := coefficients_zero_or_one _ _ _ sector_integrable sector_orthogonal
    sector_nonzero ![(3/5 : ℝ), 2/5] hr 0 (by simp)
  norm_num at h

-- Selecting exactly the first sector is an actual reproducing kernel.
example : convolution (Measure.dirac ())
      (combination Finset.univ sector ![(1 : ℝ), 0])
      (combination Finset.univ sector ![(1 : ℝ), 0]) =
      combination Finset.univ sector ![(1 : ℝ), 0] := by
  rw [convolution_combinations _ _ _ sector_integrable sector_orthogonal]
  congr 1
  funext k
  fin_cases k <;> norm_num

-- Zero reproduction exists, but it does not yield a nonempty selected sector set.
example : convolution (Measure.dirac ())
      (combination Finset.univ sector (fun _ => 0))
      (combination Finset.univ sector (fun _ => 0)) =
      combination Finset.univ sector (fun _ => 0) ∧
    (Finset.univ.filter (fun _ : Fin 2 => (0 : ℝ) = 1)) = ∅ := by
  constructor
  · rw [convolution_combinations _ _ _ sector_integrable sector_orthogonal]
    simp
  · simp

-- Changing the measure changes the permitted normalization: half the identity
-- reproduces for twice Dirac. It is not a counterexample to the SAME-measure theorem.
example : convolution ((2 : ENNReal) • Measure.dirac ())
      (fun _ _ : Unit => ((1/2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)))
      (fun _ _ : Unit => ((1/2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) =
      (fun _ _ : Unit => ((1/2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) := by
  ext x y i j
  by_cases h : i = j <;>
    norm_num [convolution, Matrix.smul_mul, Matrix.mul_smul, h, integral_smul_measure]

-- A nonzero reproduced combination chooses an actual nonempty subset.
example (a : Fin 2 → ℝ)
    (hr : convolution (Measure.dirac ()) (combination Finset.univ sector a)
      (combination Finset.univ sector a) = combination Finset.univ sector a)
    (hn : combination Finset.univ sector a ≠ 0) :
    (Finset.univ.filter (fun k => a k = 1)).Nonempty :=
  selected_nonempty _ _ _ sector_integrable sector_orthogonal sector_nonzero a hr hn

#print axioms convolution_combinations
#print axioms convolution_sector_combination
#print axioms coefficients_idempotent
#print axioms coefficients_zero_or_one
#print axioms reproduction_selects_sum
#print axioms selected_nonempty
#print axioms spectral_average_ne_three
-- Review setup: SUPPORT | diagnostic examples and axiom reports
