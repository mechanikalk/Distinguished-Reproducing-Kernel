import PrimeDirectCode
import PrimeDirectExamples
import PrimeDirectHarmonics
import PrimeThreeExample
import Mathlib.Tactic.LinearCombination

/-!
# Four signed compact responses and their complex Fourier transform

The input consists of the two public coordinates or the point at infinity.
The four readings use orders 2, 3, 4 and 5. With the positive imaginary
unit as the Fourier root, the output has exact Gaussian rational entries.
Four checked points with abscissae 0, 5, 6 and 8 witness full linear span.
-/

namespace CompactDualSpectrum.Tight

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Direct

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- Real and imaginary parts of the four unnormalized Fourier components. -/
def kernelPairs (p : Direct.Input) : Fin 4 → ℚ × ℚ :=
  let a := signed 2 p
  let b := signed 3 p
  let c := signed 4 p
  let d := signed 5 p
  ![(a+b+c+d, 0), (a-c, b-d), (a-b+c-d, 0), (a-c, d-b)]

private def readings (p : Direct.Input) : Fin 4 → ℚ :=
  ![signed 2 p, signed 3 p, signed 4 p, signed 5 p]

private noncomputable def lifted (P : P256.E.Point) (j : Fin 4) : ℂ :=
  readings (raw P) j

private theorem thirdEntry {α : Type*} (a b c d : α) : ![a,b,c,d] 2 = c := rfl
private theorem fourthEntry {α : Type*} (a b c d : α) : ![a,b,c,d] 3 = d := rfl

/-- The length-four transform at frequencies 0, 1, 2 and 3. -/
noncomputable def dftFour : Module.End ℂ (Fin 4 → ℂ) where
  toFun X := ![X 0 + X 1 + X 2 + X 3,
    X 0 - X 2 + (X 1 - X 3)*Complex.I,
    X 0 - X 1 + X 2 - X 3,
    X 0 - X 2 + (X 3 - X 1)*Complex.I]
  map_add' X Y := by funext i; fin_cases i <;> simp [thirdEntry, fourthEntry] <;> ring
  map_smul' r X := by funext i; fin_cases i <;> simp [thirdEntry, fourthEntry] <;> ring

theorem dftFour_twice (X : Fin 4 → ℂ) :
    dftFour (dftFour X) = ![4 * X 0, 4 * X 3, 4 * X 2, 4 * X 1] := by
  funext i
  fin_cases i <;> simp [dftFour, thirdEntry, fourthEntry]
  · ring
  · linear_combination 2 * (X 1 - X 3) * Complex.I_sq
  · ring
  · linear_combination 2 * (X 3 - X 1) * Complex.I_sq

theorem dftFour_injective : Function.Injective dftFour := by
  intro X Y h
  have he := congrArg dftFour h
  rw [dftFour_twice, dftFour_twice] at he
  have hn : (4 : ℂ) ≠ 0 := by norm_num
  funext i
  fin_cases i
  · exact mul_left_cancel₀ hn (congrFun he 0)
  · exact mul_left_cancel₀ hn (congrFun he 3)
  · exact mul_left_cancel₀ hn (congrFun he 2)
  · exact mul_left_cancel₀ hn (congrFun he 1)

noncomputable def kernelVector (P : P256.E.Point) : Fin 4 → ℂ := dftFour (lifted P)

theorem kernel_exact (P : P256.E.Point) (j : Fin 4) :
    kernelVector P j = ((kernelPairs (Direct.raw P) j).1 : ℂ) +
      ((kernelPairs (Direct.raw P) j).2 : ℂ) * Complex.I := by
  fin_cases j <;> simp [kernelVector, dftFour, lifted, readings, kernelPairs,
    thirdEntry, fourthEntry]

theorem kernel_injective : Function.Injective kernelVector := by
  intro P Q h
  exact tag_injective 2 (congrFun (dftFour_injective h) 0)

theorem kernel_zero : kernelVector 0 = 0 := by
  have he : lifted 0 = 0 := by
    funext i
    fin_cases i <;> simp [lifted, readings, thirdEntry, fourthEntry, raw, signed]
  rw [kernelVector, he, map_zero]

theorem kernel_neg (P : P256.E.Point) : kernelVector (-P) = -kernelVector P := by
  have he : lifted (-P) = -lifted P := by
    funext i
    fin_cases i <;> simp [lifted, readings, thirdEntry, fourthEntry, signed_neg]
  rw [kernelVector, kernelVector, he, map_neg]

theorem kernel_mem (P : P256.E.Point) (j : Fin 4) : kernelVector P j ∈ Direct.H := by
  rw [kernel_exact]
  exact K_le_H (gauss_mem _ _)

theorem kernel_nonreal : (kernelVector Examples.sample 1).im ≠ 0 := by
  have h : (kernelPairs (raw Examples.sample) 1).2 ≠ 0 := by
    rw [Examples.raw_pair.1]
    decide +kernel
  rw [kernel_exact, Complex.add_im, Complex.ratCast_im, zero_add, Complex.mul_I_im,
    Complex.ratCast_re]
  exact Rat.cast_ne_zero.mpr h

private def pointFive : P256.E.Point := .some 5
  31468013646237722594854082025316614106172411895747863909393730389177298123724 (by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    decide +kernel)

private def pointSix : P256.E.Point := .some 6
  24739918328848417526480033809572464882617473122143770809273908485596236620747 (by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    decide +kernel)

private def samplePoints : Fin 4 → P256.E.Point :=
  ![Three.atZero, pointFive, pointSix, Examples.sample]

private def sampleRows : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i => readings (raw (samplePoints i))

private theorem sample_det : sampleRows.det ≠ 0 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three]
  decide +kernel

theorem kernel_independent : LinearIndependent ℂ (kernelVector ∘ samplePoints) := by
  have h : (sampleRows.map (fun q => (q : ℂ))).det ≠ 0 := by
    rw [← Rat.cast_det]
    exact Rat.cast_ne_zero.mpr sample_det
  have hi : LinearIndependent ℂ (lifted ∘ samplePoints) :=
    Matrix.linearIndependent_rows_of_det_ne_zero h
  exact hi.map' dftFour (LinearMap.ker_eq_bot.mpr dftFour_injective)

theorem kernel_spans : Submodule.span ℂ (Set.range kernelVector) = ⊤ := by
  apply top_unique
  rw [← kernel_independent.span_eq_top_of_card_eq_finrank (by simp)]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨samplePoints i, rfl⟩

#eval List.ofFn (kernelPairs (some (8, Examples.ordinate)))
#eval List.ofFn (kernelPairs (some (8, pR - Examples.ordinate)))
#eval List.ofFn (kernelPairs none)

#print axioms kernel_exact
#print axioms kernel_injective
#print axioms kernel_zero
#print axioms kernel_neg
#print axioms kernel_mem
#print axioms kernel_nonreal
#print axioms kernel_spans

end CompactDualSpectrum.Tight
