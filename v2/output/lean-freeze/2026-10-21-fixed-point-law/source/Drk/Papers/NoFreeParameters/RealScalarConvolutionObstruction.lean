import Drk.Papers.NoFreeParameters.RealMarkerJet
import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelConvolution
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
The literal real cubic and inverse-cubic kernels on a real unit ball cannot
reproduce by scalar point integration against any positive sampling measure
whose labels lie in that ball. The contradiction uses only
the origin, a nonzero probe and its negative. It does not need a primitive
phase response, differentiation under an integral, or a choice of density.

This is an exclusion of these specified kernels and their native scalar
convolution action. It does not identify every abstract ClosureProposal with
this action, or exclude arbitrary real reproducing kernels.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.RealScalarConvolutionObstruction

open MeasureTheory Filter
open scoped InnerProductSpace

-- Review role: SUPPORT | RealScalarConvolutionObstruction.profile
def profile (compact : Bool) (t : ℝ) : ℝ :=
  if compact then (1 + t)^3 else ((1 - t)^3)⁻¹

-- Review role: BRIDGE | RealScalarConvolutionObstruction.profile_zero
theorem profile_zero (compact : Bool) : profile compact 0 = 1 := by
  cases compact <;> norm_num [profile]

/-- The even inverse-cubic defect is strictly positive away from zero on
the real ball. This is an algebraic identity, not an exchange of limits. -/
-- Review role: MAIN | RealScalarConvolutionObstruction.inverse_even_defect
theorem inverse_even_defect (t : ℝ) (ht : |t| < 1) :
    profile false t + profile false (-t) - 2 =
      2 * t^2 * (t^4 - 3*t^2 + 6) / (1 - t^2)^3 := by
  have hm : 1 - t ≠ 0 := ne_of_gt (by linarith [(abs_lt.mp ht).2])
  have hp : 1 + t ≠ 0 := ne_of_gt (by linarith [(abs_lt.mp ht).1])
  have hs : 1 - t^2 ≠ 0 := by
    have : 1 - t^2 = (1 - t) * (1 + t) := by ring
    rw [this]
    exact mul_ne_zero hm hp
  simp only [profile, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add]
  field_simp
  ring

-- Review role: MAIN | RealScalarConvolutionObstruction.even_defect_nonneg
theorem even_defect_nonneg (compact : Bool) (t : ℝ) (ht : |t| < 1) :
    0 ≤ profile compact t + profile compact (-t) - 2 := by
  cases compact
  · rw [inverse_even_defect t ht]
    have hp : 0 < t^4 - 3*t^2 + 6 := by nlinarith [sq_nonneg (t^2 - 3/2)]
    have hs : 0 < 1 - t^2 := by
      have hh := mul_pos (sub_pos.mpr (abs_lt.mp ht).2)
        (show 0 < 1 + t by linarith [(abs_lt.mp ht).1])
      nlinarith
    positivity
  · dsimp [profile]
    nlinarith [sq_nonneg t]

-- Review role: MAIN | RealScalarConvolutionObstruction.even_defect_zero_iff
theorem even_defect_zero_iff (compact : Bool) (t : ℝ) (ht : |t| < 1) :
    profile compact t + profile compact (-t) - 2 = 0 ↔ t = 0 := by
  constructor
  · intro h
    cases compact
    · rw [inverse_even_defect t ht] at h
      have hp : 0 < t^4 - 3*t^2 + 6 := by nlinarith [sq_nonneg (t^2 - 3/2)]
      have hs : 0 < 1 - t^2 := by
        have hh := mul_pos (sub_pos.mpr (abs_lt.mp ht).2)
          (show 0 < 1 + t by linarith [(abs_lt.mp ht).1])
        nlinarith
      have hz := (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 3 (ne_of_gt hs))
      have hsq : t^2 = 0 := by nlinarith
      nlinarith [sq_nonneg t]
    · dsimp [profile] at h
      nlinarith [sq_nonneg t]
  · rintro rfl
    norm_num [profile_zero]

section Integral
variable {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Origin return for the two opposite probes forces the probe coordinate
to vanish almost everywhere. All three integrability inputs are literal
specializations of the reproduction integrals at the origin. -/
-- Review role: MAIN | RealScalarConvolutionObstruction.coordinate_zero_of_origin_return
theorem coordinate_zero_of_origin_return (compact : Bool) (μ : Measure Ω)
    (t : Ω → ℝ) (ht : ∀ᵐ x ∂μ, |t x| < 1)
    (hi0 : Integrable (fun _ : Ω => (1 : ℝ)) μ)
    (hip : Integrable (fun x => profile compact (t x)) μ)
    (him : Integrable (fun x => profile compact (-t x)) μ)
    (h0 : (∫ _ : Ω, (1 : ℝ) ∂μ) = 1)
    (hp : (∫ x, profile compact (t x) ∂μ) = 1)
    (hm : (∫ x, profile compact (-t x) ∂μ) = 1) :
    t =ᵐ[μ] 0 := by
  let f := fun x => profile compact (t x) + profile compact (-t x) - 2
  have hi2 : Integrable (fun _ : Ω => (2 : ℝ)) μ := by simpa using hi0.const_mul 2
  have hi : Integrable f μ := (hip.add him).sub hi2
  have hfi : (∫ x, f x ∂μ) = 0 := by
    dsimp [f]
    have hsub := integral_sub (hip.add him) hi2
    simp only [Pi.add_apply] at hsub
    rw [hsub, integral_add hip him]
    have hc : (∫ _ : Ω, (2 : ℝ) ∂μ) = 2 := by
      calc
        _ = ∫ _ : Ω, 2 * (1 : ℝ) ∂μ := by simp
        _ = 2 * ∫ _ : Ω, (1 : ℝ) ∂μ := integral_const_mul 2 _
        _ = 2 := by rw [h0]; norm_num
    rw [hp, hm, hc]
    norm_num
  have hfnon : 0 ≤ᵐ[μ] f := ht.mono fun x hx => even_defect_nonneg compact (t x) hx
  have hf := (integral_eq_zero_iff_of_nonneg_ae hfnon hi).mp hfi
  filter_upwards [ht, hf] with x hx hfx
  exact (even_defect_zero_iff compact (t x) hx).mp hfx

/-- Four exact returns of the literal signed kernel are already inconsistent:
(0,0), (z,0), (-z,0), and (z,z). -/
-- Review role: MAIN | RealScalarConvolutionObstruction.no_four_probe_return
theorem no_four_probe_return (compact : Bool) (μ : Measure Ω)
    (label : Ω → E) (z : E) (hz : z ≠ 0) (hzball : ‖z‖ < 1)
    (hbound : ∀ᵐ x ∂μ, |inner ℝ z (label x)| < 1)
    (hi0 : Integrable (fun _ : Ω => (1 : ℝ)) μ)
    (hip : Integrable (fun x => RealMarkerJet.kernel compact z (label x)) μ)
    (him : Integrable (fun x => RealMarkerJet.kernel compact (-z) (label x)) μ)
    (h0 : (∫ _ : Ω, (1 : ℝ) ∂μ) = 1)
    (hp : (∫ x, RealMarkerJet.kernel compact z (label x) ∂μ) = 1)
    (hm : (∫ x, RealMarkerJet.kernel compact (-z) (label x) ∂μ) = 1)
    (hdiag : (∫ x, RealMarkerJet.kernel compact z (label x) *
      RealMarkerJet.kernel compact (label x) z ∂μ) = RealMarkerJet.kernel compact z z) :
    False := by
  have heq := coordinate_zero_of_origin_return compact μ (fun x => inner ℝ z (label x))
    hbound hi0 hip (by simpa [RealMarkerJet.kernel, profile] using him) h0 hp
    (by simpa [RealMarkerJet.kernel, profile] using hm)
  have he : (∫ x, RealMarkerJet.kernel compact z (label x) *
      RealMarkerJet.kernel compact (label x) z ∂μ) = 1 := by
    calc
      _ = ∫ _ : Ω, (1 : ℝ) ∂μ := integral_congr_ae (heq.mono fun x hx => by
        change inner ℝ z (label x) = 0 at hx
        have hx' : inner ℝ (label x) z = 0 := (real_inner_comm _ _).trans hx
        cases compact <;> simp [RealMarkerJet.kernel, hx, hx'])
      _ = 1 := h0
  have hd := he.symm.trans hdiag
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hn2 : 0 < ‖z‖^2 := sq_pos_of_pos hn
  have hnlt : ‖z‖^2 < 1 := by nlinarith
  cases compact
  · simp only [RealMarkerJet.kernel, Bool.false_eq_true, ↓reduceIte,
      real_inner_self_eq_norm_sq] at hd
    have hr : (1 - ‖z‖^2)^3 = 1 := by
      simpa using congrArg (fun x : ℝ => x⁻¹) hd.symm
    have hpos : 0 < 1 - ‖z‖^2 := by linarith
    have hsq : (1 - ‖z‖^2)^2 < 1 := by nlinarith
    nlinarith [mul_pos hpos (show 0 < ‖z‖^2 by exact hn2)]
  · simp only [RealMarkerJet.kernel, ↓reduceIte, real_inner_self_eq_norm_sq] at hd
    nlinarith [sq_nonneg (‖z‖^2)]

end Integral

section Ball
variable {E Ω State : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω]

-- Review role: SUPPORT | RealScalarConvolutionObstruction.Ball
abbrev Ball (E : Type*) [NormedAddCommGroup E] := {x : E // ‖x‖ < 1}

-- Review role: SUPPORT | RealScalarConvolutionObstruction.ballKernel
def ballKernel (compact : Bool) (x y : Ball E) : ℝ :=
  RealMarkerJet.kernel compact x.val y.val

-- Review role: BRIDGE | RealScalarConvolutionObstruction.ballKernel_nonzero
theorem ballKernel_nonzero (compact : Bool) : (ballKernel compact : Ball E → Ball E → ℝ) ≠ 0 := by
  intro h
  let o : Ball E := ⟨0, by simp⟩
  have he := congrFun (congrFun h o) o
  cases compact <;> norm_num [ballKernel, o, RealMarkerJet.kernel] at he

/-- The prescribed sampling points themselves lie in the real chart; this
supplies the inverse-cubic denominator bounds automatically. -/
-- Review role: MAIN | RealScalarConvolutionObstruction.no_ball_reproduction
theorem no_ball_reproduction (compact : Bool) (μ : Measure Ω)
    (label : Ω → Ball E) (z : Ball E) (hz : z.val ≠ 0)
    (hi : Drk.DRK.CarriedKernelConvolution.IntegrableKernel μ label
      (fun a b : ℝ => a * b) (ballKernel compact))
    (hr : Drk.DRK.CarriedKernelConvolution.convolution μ label
      (fun a b : ℝ => a * b) (ballKernel compact) = ballKernel compact) : False := by
  let o : Ball E := ⟨0, by simp⟩
  let nz : Ball E := ⟨-z.val, by simpa using z.property⟩
  have hbound : ∀ᵐ x ∂μ, |inner ℝ z.val (label x).val| < 1 :=
    Filter.Eventually.of_forall (fun x => by
      have hzlt := z.property
      have hxlt := (label x).property
      have hh := mul_lt_mul_of_pos_right hxlt (show (0 : ℝ) < 1 by norm_num)
      have hm := mul_le_mul_of_nonneg_right (le_of_lt hzlt) (norm_nonneg (label x).val)
      exact (abs_real_inner_le_norm _ _).trans_lt (by nlinarith))
  have hret (x y : Ball E) := congrFun (congrFun hr x) y
  apply no_four_probe_return compact μ (fun x => (label x).val) z.val hz z.property hbound
  · simpa [ballKernel, RealMarkerJet.kernel, o] using hi o o
  · simpa [ballKernel, RealMarkerJet.kernel, o] using hi z o
  · simpa [ballKernel, RealMarkerJet.kernel, o, nz] using hi nz o
  · simpa [Drk.DRK.CarriedKernelConvolution.convolution,
      ballKernel, RealMarkerJet.kernel, o] using hret o o
  · simpa [Drk.DRK.CarriedKernelConvolution.convolution,
      ballKernel, RealMarkerJet.kernel, o] using hret z o
  · simpa [Drk.DRK.CarriedKernelConvolution.convolution,
      ballKernel, RealMarkerJet.kernel, o, nz] using hret nz o
  · exact hret z z

/-- The action evaluates the input's carried kernel by its literal scalar
convolution. No primitive-response condition is used in its definition. -/
-- Review role: BRIDGE | RealScalarConvolutionObstruction.proposal
def proposal (compact : Bool) (μ : Measure Ω) (label : Ω → Ball E)
    (kernelIn : State → Ball E → Ball E → ℝ)
    (extra : State → Prop) (next : State → State) :
    Drk.DRK.ClosureProposal (Ball E → Ball E → ℝ) State :=
  Drk.DRK.CarriedKernelConvolution.proposal (ballKernel compact)
    (ballKernel_nonzero compact) μ label (fun a b => a * b) kernelIn extra next

/-- The contradiction's integral hypotheses are supplied by one actual
admitted transition of the specified convolution construction. -/
-- Review role: MAIN | RealScalarConvolutionObstruction.no_transition
theorem no_transition (compact : Bool) (μ : Measure Ω) (label : Ω → Ball E)
    (kernelIn : State → Ball E → Ball E → ℝ)
    (extra : State → Prop) (next : State → State) (z : Ball E) (hz : z.val ≠ 0)
    (D : (proposal compact μ label kernelIn extra next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  intro h
  obtain ⟨hi, hr⟩ := Drk.DRK.CarriedKernelConvolution.reproduction_of_transition
    (ballKernel compact) (ballKernel_nonzero compact) μ label (fun a b => a * b)
    kernelIn extra next D h
  exact no_ball_reproduction compact μ label z hz hi hr

-- Review role: MAIN | RealScalarConvolutionObstruction.no_branch
theorem no_branch (compact : Bool) (μ : Measure Ω) (label : Ω → Ball E)
    (kernelIn : State → Ball E → Ball E → ℝ)
    (extra : State → Prop) (next : State → State) (z : Ball E) (hz : z.val ≠ 0)
    (D : (proposal compact μ label kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact no_transition compact μ label kernelIn extra next z hz D s t ht

/-- Every nontrivial real inner-product carrier supplies the interior probe;
there is no additional response or chosen-direction premise. -/
-- Review role: MAIN | RealScalarConvolutionObstruction.no_branch_of_nontrivial
theorem no_branch_of_nontrivial [Nontrivial E]
    (compact : Bool) (μ : Measure Ω) (label : Ω → Ball E)
    (kernelIn : State → Ball E → Ball E → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (proposal compact μ label kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  obtain ⟨z, hz⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hzb : ‖z‖ < 1 := by rw [hz]; norm_num
  have hzne : z ≠ 0 := by intro h; simp [h] at hz
  exact no_branch compact μ label kernelIn extra next ⟨z, hzb⟩ hzne D

end Ball
end Drk.FPL.RealScalarConvolutionObstruction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
