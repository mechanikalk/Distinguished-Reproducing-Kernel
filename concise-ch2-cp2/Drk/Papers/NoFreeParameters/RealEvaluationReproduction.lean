import Drk.Papers.NoFreeParameters.RealScalarConvolutionObstruction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

/-!
Native real evaluation energy implies literal point-kernel convolution.
Polarization needs only the two sections and their sum. Alternatively an
isometric L² realization, identified almost everywhere with the SAME point
evaluations, supplies those energies. No whole-state action is identified
with a separately chosen convolution operator.

The native energy identity and the kernel shape remain explicit geometric
identifications. Abstract `Analytic.Realizes` alone supplies neither. This
module proves the analytic bridge and its actual signed-kernel obstruction.
-/

noncomputable section
namespace Drk.FPL.RealEvaluationReproduction

open MeasureTheory
open scoped InnerProductSpace

variable {Ω H X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equality of the native point-sampling energy and the Hilbert norm. -/
-- Review role: SUPPORT | RealEvaluationReproduction.Energy
def Energy (μ : Measure Ω) (eval : Ω → H →L[ℝ] ℝ) (u : H) : Prop :=
  Integrable (fun x => (eval x u)^2) μ ∧
    (∫ x, (eval x u)^2 ∂μ) = ‖u‖^2

/-- Three native energy identities derive product integrability and Gram
reproduction, rather than assuming a scalar convolution formula. -/
-- Review role: MAIN | RealEvaluationReproduction.gram_of_three_energies
theorem gram_of_three_energies (μ : Measure Ω) (eval : Ω → H →L[ℝ] ℝ)
    (u v : H) (hu : Energy μ eval u) (hv : Energy μ eval v)
    (hsum : Energy μ eval (u + v)) :
    Integrable (fun x => eval x u * eval x v) μ ∧
      (∫ x, eval x u * eval x v ∂μ) = inner ℝ u v := by
  have heq : (fun x => eval x u * eval x v) =
      (fun x => (1 / 2 : ℝ) * ((eval x (u + v))^2 - (eval x u)^2 - (eval x v)^2)) := by
    funext x
    rw [map_add]
    ring
  rw [heq]
  refine ⟨((hsum.1.sub hu.1).sub hv.1).const_mul (1 / 2), ?_⟩
  have hsub := integral_sub (hsum.1.sub hu.1) hv.1
  simp only [Pi.sub_apply] at hsub
  rw [integral_const_mul, hsub, integral_sub hsum.1 hu.1,
    hsum.2, hu.2, hv.2, norm_add_sq_real]
  ring

/-- An actual L² isometry supplies native energy only after its represented
functions have been identified with these point evaluations. -/
-- Review role: BRIDGE | RealEvaluationReproduction.energy_of_L2_realization
theorem energy_of_L2_realization (μ : Measure Ω) (eval : Ω → H →L[ℝ] ℝ)
    (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (hpoint : ∀ u, ∀ᵐ x ∂μ, eval x u = J u x) (u : H) : Energy μ eval u := by
  have heq : (fun x => (eval x u)^2) =ᵐ[μ]
      (fun x => inner ℝ (J u x) (J u x)) := by
    filter_upwards [hpoint u] with x hx
    rw [hx]
    simp [pow_two]
  refine ⟨(L2.integrable_inner (J u) (J u)).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, ← L2.inner_def, J.inner_map_map,
    real_inner_self_eq_norm_sq]

section Sections

variable [CompleteSpace H]

-- Review role: SUPPORT | RealEvaluationReproduction.sectionAt
def sectionAt (E : X → H →L[ℝ] ℝ) (a : X) : H := (E a).adjoint 1

-- Review role: SUPPORT | RealEvaluationReproduction.scalarKernel
def scalarKernel (E : X → H →L[ℝ] ℝ) (a b : X) : ℝ := E a (sectionAt E b)

omit [MeasurableSpace Ω] in
set_option backward.isDefEq.respectTransparency false in
-- Review role: BRIDGE | RealEvaluationReproduction.section_inner
theorem section_inner (E : X → H →L[ℝ] ℝ) (a b : X) :
    inner ℝ (sectionAt E a) (sectionAt E b) = scalarKernel E a b := by
  rw [sectionAt, ContinuousLinearMap.adjoint_inner_left]
  simp [scalarKernel, sectionAt, RCLike.inner_apply]

omit [MeasurableSpace Ω] in
-- Review role: BRIDGE | RealEvaluationReproduction.scalarKernel_symm
theorem scalarKernel_symm (E : X → H →L[ℝ] ℝ) (a b : X) :
    scalarKernel E a b = scalarKernel E b a := by
  rw [← section_inner, ← section_inner]
  exact real_inner_comm _ _

/-- Native energies of the SAME actual sections and their sums force exact
point convolution. The sample labels and positive measure stay unchanged. -/
-- Review role: MAIN | RealEvaluationReproduction.convolution_of_section_energies
theorem convolution_of_section_energies (μ : Measure Ω) (label : Ω → X)
    (E : X → H →L[ℝ] ℝ)
    (hsection : ∀ a, Energy μ (fun x => E (label x)) (sectionAt E a))
    (hsum : ∀ a b, Energy μ (fun x => E (label x)) (sectionAt E a + sectionAt E b))
    (a b : X) :
    Integrable (fun x => scalarKernel E a (label x) * scalarKernel E (label x) b) μ ∧
      (∫ x, scalarKernel E a (label x) * scalarKernel E (label x) b ∂μ) =
        scalarKernel E a b := by
  have heq : (fun x => scalarKernel E a (label x) * scalarKernel E (label x) b) =
      (fun x => E (label x) (sectionAt E a) * E (label x) (sectionAt E b)) := by
    funext x
    rw [scalarKernel_symm E a (label x)]
    rfl
  rw [heq]
  simpa only [section_inner] using gram_of_three_energies μ (fun x => E (label x))
    (sectionAt E a) (sectionAt E b) (hsection a) (hsection b) (hsum a b)

/-- Full native Parseval is more than sufficient for the preceding finite
section argument; no assertion about a proposal's action is required. -/
-- Review role: BRIDGE | RealEvaluationReproduction.convolution_of_parseval
theorem convolution_of_parseval (μ : Measure Ω) (label : Ω → X)
    (E : X → H →L[ℝ] ℝ)
    (henergy : ∀ u, Energy μ (fun x => E (label x)) u) (a b : X) :
    Integrable (fun x => scalarKernel E a (label x) * scalarKernel E (label x) b) μ ∧
      (∫ x, scalarKernel E a (label x) * scalarKernel E (label x) b ∂μ) =
        scalarKernel E a b :=
  convolution_of_section_energies μ label E (fun _ => henergy _) (fun _ _ => henergy _) a b

/-- For the literal signed real kernels, native evaluation Parseval is
impossible. No independently supplied convolution action occurs here. -/
-- Review role: MAIN | RealEvaluationReproduction.no_signed_kernel_of_parseval
theorem no_signed_kernel_of_parseval
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [Nontrivial B]
    (compact : Bool) (μ : Measure Ω) (label : Ω → RealScalarConvolutionObstruction.Ball B)
    (E : RealScalarConvolutionObstruction.Ball B → H →L[ℝ] ℝ)
    (hshape : ∀ a b, scalarKernel E a b = RealScalarConvolutionObstruction.ballKernel compact a b)
    (henergy : ∀ u, Energy μ (fun x => E (label x)) u) : False := by
  obtain ⟨z, hz⟩ := exists_norm_eq B (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hzb : ‖z‖ < 1 := by rw [hz]; norm_num
  have hzne : z ≠ 0 := by intro h; simp [h] at hz
  apply RealScalarConvolutionObstruction.no_ball_reproduction compact μ label ⟨z, hzb⟩ hzne
  · intro a b
    simpa only [hshape] using (convolution_of_parseval μ label E henergy a b).1
  · funext a b
    simpa only [Drk.DRK.CarriedKernelConvolution.convolution, hshape] using
      (convolution_of_parseval μ label E henergy a b).2

end Sections
end Drk.FPL.RealEvaluationReproduction
