import Drk.Papers.NoFreeParameters.RealEvaluationReproduction

noncomputable section
open MeasureTheory
open Drk.FPL RealEvaluationReproduction

-- Native energy is satisfiable: the real constant-section RKHS on one point
-- has exactly its ordinary L² metric. No blanket rejection of real RKHSs.
example (u : ℝ) :
    Energy (Measure.dirac ()) (fun _ : Unit => ContinuousLinearMap.id ℝ ℝ) u := by
  simp [Energy, Real.norm_eq_abs, sq_abs]

example : scalarKernel (fun _ : Unit => ContinuousLinearMap.id ℝ ℝ) () () = 1 := by
  simp [scalarKernel, sectionAt]

-- Native energies on only the two sections and their sum suffice; full
-- Parseval, density and an assigned convolution action are unnecessary.
example {X Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : Measure Ω) (label : Ω → X) (E : X → H →L[ℝ] ℝ)
    (hsection : ∀ a, Energy μ (fun x => E (label x)) (sectionAt E a))
    (hsum : ∀ a b, Energy μ (fun x => E (label x)) (sectionAt E a + sectionAt E b))
    (a b : X) :
    (∫ x, scalarKernel E a (label x) * scalarKernel E (label x) b ∂μ) =
      scalarKernel E a b :=
  (convolution_of_section_energies μ label E hsection hsum a b).2

-- A genuine point-preserving L² isometry supplies the energy input and
-- therefore contradicts the literal signed real kernel shape directly.
example {Ω H B : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [Nontrivial B]
    (compact : Bool) (μ : Measure Ω) (label : Ω → RealScalarConvolutionObstruction.Ball B)
    (E : RealScalarConvolutionObstruction.Ball B → H →L[ℝ] ℝ)
    (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (hpoint : ∀ u, ∀ᵐ x ∂μ, E (label x) u = J u x)
    (hshape : ∀ a b, scalarKernel E a b = RealScalarConvolutionObstruction.ballKernel compact a b) :
    False :=
  no_signed_kernel_of_parseval compact μ label E hshape
    (energy_of_L2_realization μ (fun x => E (label x)) J hpoint)

#print axioms gram_of_three_energies
#print axioms energy_of_L2_realization
#print axioms section_inner
#print axioms scalarKernel_symm
#print axioms convolution_of_section_energies
#print axioms convolution_of_parseval
#print axioms no_signed_kernel_of_parseval
