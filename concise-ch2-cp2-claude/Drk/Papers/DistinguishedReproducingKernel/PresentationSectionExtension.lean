import Drk.Papers.DistinguishedReproducingKernel.Analytic
import Drk.Papers.DistinguishedReproducingKernel.KernelSectionExtension

/-!
Recover the section operator from finite presentation limits for one fixed
configuration. The section images are calculated data, not a selected return
formula. A readout is initially just a function of finite coefficients; its
linearity follows from the calculated stage formula and uniqueness of limits.

The same calculated images must satisfy the same RKHS Gram identity before
the existing dense-span extension applies. Exact return of the abstract kernel
component alone is not asserted to supply that identity. All labels X occur;
no anchor-line family is silently substituted for the dense section family.
Nothing here requires linearity of the whole-state successor, continuity of
that successor in configuration parameters, or interchange of derivatives and
limits. This module does not select the produced section images.
-/

noncomputable section
namespace Drk.DRK.PresentationSectionExtension

open Filter Topology
open KernelSectionExtension

variable {X H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {l : Filter I} {stage : I → X → H} {ψ : X → H}

/-- Pointwise convergence of calculated section images passes through each
finite expansion. No uniform convergence or operator hypothesis is needed. -/
-- Review role: BRIDGE | PresentationSectionExtension.linearCombination_tendsto
theorem linearCombination_tendsto
    (hstage : ∀ x, Tendsto (fun i => stage i x) l (𝓝 (ψ x)))
    (c : X →₀ ℂ) :
    Tendsto (fun i => Finsupp.linearCombination ℂ (stage i) c) l
      (𝓝 (Finsupp.linearCombination ℂ ψ c)) := by
  classical
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  exact tendsto_finset_sum _ fun x _ => (hstage x).const_smul (c x)

variable [NeBot l]

/-- An arbitrary finite-content readout with the calculated presentation
limits equals the finite linear combination of the produced section images.
Linearity is a conclusion, not a property supplied for the readout. -/
-- Review role: BRIDGE | PresentationSectionExtension.finite_readout_eq
theorem finite_readout_eq
    (hstage : ∀ x, Tendsto (fun i => stage i x) l (𝓝 (ψ x)))
    (R : (X →₀ ℂ) → H)
    (hR : ∀ c, Tendsto (fun i => Finsupp.linearCombination ℂ (stage i) c)
      l (𝓝 (R c))) :
    R = Finsupp.linearCombination ℂ ψ := by
  funext c
  exact tendsto_nhds_unique (hR c) (linearCombination_tendsto hstage c)

/-- The actual output of the same realized action inherits a calculated
finite presentation formula through any continuous section-content readout.
Only the output readout is continuous; the whole-state action need not be. -/
-- Review role: BRIDGE | PresentationSectionExtension.actual_readout_eq_of_realizes
theorem actual_readout_eq_of_realizes
    {Kernel State : Type*} [Zero Kernel] [TopologicalSpace (Kernel × State)]
    (A : Analytic.Presentations State (Kernel × State) I)
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    {s : State} {output : Kernel × State} (hout : P.action s = some output)
    (readout : Kernel × State → H) (hreadout : Continuous readout)
    (p : A.presentation s) (c : X →₀ ℂ)
    (hcalc : ∀ᶠ i in l, readout (A.value s p i) =
      Finsupp.linearCombination ℂ (stage i) c)
    (hstage : ∀ x, Tendsto (fun i => stage i x) l (𝓝 (ψ x))) :
    readout output = Finsupp.linearCombination ℂ ψ c := by
  have hactual := hreadout.tendsto output |>.comp ((hreal s output).mp hout p)
  have hfinite := hactual.congr' hcalc
  exact tendsto_nhds_unique hfinite (linearCombination_tendsto hstage c)

/-- Finite complex linearity is inherited even before Gram preservation is
used. The section-content operator belongs to a fixed configuration. -/
-- Review role: BRIDGE | PresentationSectionExtension.finite_readout_add_smul
theorem finite_readout_add_smul
    (hstage : ∀ x, Tendsto (fun i => stage i x) l (𝓝 (ψ x)))
    (R : (X →₀ ℂ) → H)
    (hR : ∀ c, Tendsto (fun i => Finsupp.linearCombination ℂ (stage i) c)
      l (𝓝 (R c))) (c d : X →₀ ℂ) (a : ℂ) :
    R (c + a • d) = R c + a • R d := by
  rw [finite_readout_eq hstage R hR, map_add, map_smul]

variable [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- The dense-section extension constructed from these same images recovers
every actual finite-content readout. -/
-- Review role: BRIDGE | PresentationSectionExtension.operator_finite_readout
theorem operator_finite_readout
    (hstage : ∀ x, Tendsto (fun i => stage i x) l (𝓝 (ψ x)))
    (R : (X →₀ ℂ) → H)
    (hR : ∀ c, Tendsto (fun i => Finsupp.linearCombination ℂ (stage i) c)
      l (𝓝 (R c)))
    (hgram : GramPreserving ψ) (c : X →₀ ℂ) :
    operator ψ (Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H x 1) c) =
      R c := by
  rw [finite_readout_eq hstage R hR]
  classical
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    operator_section ψ hgram]

/-- Exact Gram preservation supplies norm preservation for the finite readout;
boundedness is not separately requested. -/
-- Review role: BRIDGE | PresentationSectionExtension.finite_readout_norm
theorem finite_readout_norm
    (hstage : ∀ x, Tendsto (fun i => stage i x) l (𝓝 (ψ x)))
    (R : (X →₀ ℂ) → H)
    (hR : ∀ c, Tendsto (fun i => Finsupp.linearCombination ℂ (stage i) c)
      l (𝓝 (R c)))
    (hgram : GramPreserving ψ) (c : X →₀ ℂ) :
    ‖R c‖ = ‖Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H x 1) c‖ := by
  rw [← operator_finite_readout hstage R hR hgram c]
  exact norm_preserved ψ hgram _

/-- Different finite presentations of the SAME input section give the same
produced content. This derives well-definedness on the actual section span. -/
-- Review role: BRIDGE | PresentationSectionExtension.finite_readout_congr
theorem finite_readout_congr
    (hstage : ∀ x, Tendsto (fun i => stage i x) l (𝓝 (ψ x)))
    (R : (X →₀ ℂ) → H)
    (hR : ∀ c, Tendsto (fun i => Finsupp.linearCombination ℂ (stage i) c)
      l (𝓝 (R c)))
    (hgram : GramPreserving ψ) {c d : X →₀ ℂ}
    (hcd : Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H x 1) c =
      Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H x 1) d) :
    R c = R d := by
  rw [← operator_finite_readout hstage R hR hgram c,
    ← operator_finite_readout hstage R hR hgram d, hcd]

/-- Any continuous complex-linear extension agreeing with the actual finite
readouts is the same derived operator on the ENTIRE RKHS. -/
-- Review role: BRIDGE | PresentationSectionExtension.operator_unique_of_finite_readout
theorem operator_unique_of_finite_readout
    (hstage : ∀ x, Tendsto (fun i => stage i x) l (𝓝 (ψ x)))
    (R : (X →₀ ℂ) → H)
    (hR : ∀ c, Tendsto (fun i => Finsupp.linearCombination ℂ (stage i) c)
      l (𝓝 (R c)))
    (hgram : GramPreserving ψ) (T : H →L[ℂ] H)
    (hT : ∀ c, T (Finsupp.linearCombination ℂ
      (fun x => RKHS.kerFun H x 1) c) = R c) :
    operator ψ = T := by
  apply operator_unique ψ hgram T
  intro x
  have hx := hT (Finsupp.single x 1)
  rw [finite_readout_eq hstage R hR] at hx
  simpa using hx

end Drk.DRK.PresentationSectionExtension
