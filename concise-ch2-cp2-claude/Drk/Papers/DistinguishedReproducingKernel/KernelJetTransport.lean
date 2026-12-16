import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Topology.Algebra.Module.LinearMap

/-!
Derivative transport on the same closed kernel-section carrier.

The section-core, derivative-membership, jet-induction and jet-transport
arguments are ported from the non-arithmetic part of
`papers/riemann-hypothesis/spectral-compatibility-proof/KernelCoreTransport.lean`
in the parent FPL project, and generalized to a nontrivially normed field.
No arithmetic source is imported. The parameterized-flow derivative bridge
then derives generator intertwining from the same supplied flow identity.

These are transport implications. They do not identify an arbitrary datum's
action with a chosen section transport, nor assert differentiability without
its derivative hypotheses. No response dimension or exhaustion is imposed.
-/

noncomputable section
namespace Drk.DRK.KernelJetTransport

open Filter Topology
open scoped InnerProductSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The closed linear span of the original sections, over their native field. -/
-- Review role: SUPPORT | KernelJetTransport.sectionCore
def sectionCore (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {I E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (k : I → E) :
    Submodule 𝕜 E := (Submodule.span 𝕜 (Set.range k)).topologicalClosure

-- Review role: SUPPORT | KernelJetTransport.section_mem_core
theorem section_mem_core (k : I → E) (i : I) : k i ∈ sectionCore 𝕜 k :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))

/-- Derivative membership follows from closedness of the original section
span and membership of its difference quotients. -/
-- Review role: BRIDGE | KernelJetTransport.response_derivative_mem_core
theorem response_derivative_mem_core (k : I → E) (f : 𝕜 → E)
    (hf : ∀ z, f z ∈ sectionCore 𝕜 k) {z : 𝕜} {v : E}
    (hd : HasDerivAt f v z) : v ∈ sectionCore 𝕜 k := by
  have hs : Submodule.span 𝕜 (f '' Set.univ) ≤ sectionCore 𝕜 k := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, _, rfl⟩
    exact hf w
  have hc : closure (Submodule.span 𝕜 (f '' Set.univ) : Set E) ⊆
      (sectionCore 𝕜 k : Set E) :=
    closure_minimal hs (Submodule.isClosed_topologicalClosure _)
  rw [← hd.deriv]
  exact hc (range_deriv_subset_closure_span_image f dense_univ (Set.mem_range_self z))

/-- Every iterated derivative stays in the same closed section span;
membership at later orders is a conclusion of induction. -/
-- Review role: BRIDGE | KernelJetTransport.response_jets_mem_core
theorem response_jets_mem_core (k : I → E) (f : ℕ → 𝕜 → E)
    (hzero : ∀ z, f 0 z ∈ sectionCore 𝕜 k)
    (hstep : ∀ n z, HasDerivAt (f n) (f (n + 1) z) z) (n : ℕ) (z : 𝕜) :
    f n z ∈ sectionCore 𝕜 k := by
  induction n generalizing z with
  | zero => exact hzero z
  | succ n ih => exact response_derivative_mem_core k (f n) ih (hstep n z)

/-- When order zero consists of the original sections, its membership is
supplied by the section construction instead of a separate core premise. -/
-- Review role: BRIDGE | KernelJetTransport.section_jets_mem_core
theorem section_jets_mem_core (k : I → E) (p : 𝕜 → I) (f : ℕ → 𝕜 → E)
    (hzero : ∀ z, f 0 z = k (p z))
    (hstep : ∀ n z, HasDerivAt (f n) (f (n + 1) z) z) (n : ℕ) (z : 𝕜) :
    f n z ∈ sectionCore 𝕜 k := by
  apply response_jets_mem_core k f _ hstep n z
  intro w
  rw [hzero w]
  exact section_mem_core k (p w)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Differentiate the original section transport; no separate covariance
equation is supplied for any later response jet. -/
-- Review role: BRIDGE | KernelJetTransport.transport_response_jets
theorem transport_response_jets (U : E →L[𝕜] H) (f : ℕ → 𝕜 → E) (g : ℕ → 𝕜 → H)
    (hzero : ∀ z, U (f 0 z) = g 0 z)
    (hf : ∀ n z, HasDerivAt (f n) (f (n + 1) z) z)
    (hg : ∀ n z, HasDerivAt (g n) (g (n + 1) z) z) (n : ℕ) (z : 𝕜) :
    U (f n z) = g n z := by
  induction n generalizing z with
  | zero => exact hzero z
  | succ n ih =>
    have h := U.hasFDerivAt.comp_hasDerivAt z (hf n z)
    change HasDerivAt (fun w => U (f n w)) (U (f (n + 1) z)) z at h
    rw [show (fun w => U (f n w)) = g n from funext ih] at h
    exact h.unique (hg n z)

/-- Vectorwise derivatives suffice: a generator on a section or jet domain
need not be a bounded operator, and the flow need not be differentiable in
operator norm. The readout is the same continuous linear map. -/
-- Review role: BRIDGE | KernelJetTransport.generator_intertwining_of_vector_derivatives
theorem generator_intertwining_of_vector_derivatives (j : E →L[𝕜] H)
    (U : 𝕜 → H → H) (M : 𝕜 → E → E) (Q : H → H) (q : E → E) (v : E)
    (hU : HasDerivAt (fun t => U t (j v)) (Q (j v)) 0)
    (hM : HasDerivAt (fun t => M t v) (q v) 0)
    (hflow : ∀ᶠ t in 𝓝 (0 : 𝕜), U t (j v) = j (M t v)) : Q (j v) = j (q v) := by
  have hright : HasDerivAt (fun t => j (M t v)) (j (q v)) 0 :=
    j.hasFDerivAt.comp_hasDerivAt 0 hM
  exact hU.unique (hright.congr_of_eventuallyEq hflow)

/-- An operator-norm derivative also supplies the vectorwise bridge when
available. Initial-value or dimension inputs are unneeded. -/
-- Review role: BRIDGE | KernelJetTransport.flow_generator_intertwining
theorem flow_generator_intertwining (j : E →L[𝕜] H)
    (U : 𝕜 → H →L[𝕜] H) (M : 𝕜 → E →L[𝕜] E)
    (Q : H →L[𝕜] H) (q : E →L[𝕜] E)
    (hU : HasDerivAt U Q 0) (hM : HasDerivAt M q 0) (v : E)
    (hflow : ∀ᶠ t in 𝓝 (0 : 𝕜), U t (j v) = j (M t v)) : Q (j v) = j (q v) := by
  have hleft : HasDerivAt (fun t => U t (j v)) (Q (j v)) 0 := by
    simpa using hU.clm_apply (hasDerivAt_const (0 : 𝕜) (j v))
  have hmatrix : HasDerivAt (fun t => M t v) (q v) 0 := by
    simpa using hM.clm_apply (hasDerivAt_const (0 : 𝕜) v)
  exact generator_intertwining_of_vector_derivatives j (fun t w => U t w)
    (fun t w => M t w) Q q v hleft hmatrix hflow

/-- The pointwise derivative identity assembles into an equality of the
same continuous linear maps. Its real-field specialization is the bridge
from a realized one-parameter flow to its carrier generator. -/
-- Review role: BRIDGE | KernelJetTransport.flow_generator_comp
theorem flow_generator_comp (j : E →L[𝕜] H)
    (U : 𝕜 → H →L[𝕜] H) (M : 𝕜 → E →L[𝕜] E)
    (Q : H →L[𝕜] H) (q : E →L[𝕜] E)
    (hU : HasDerivAt U Q 0) (hM : HasDerivAt M q 0)
    (hflow : ∀ᶠ t in 𝓝 (0 : 𝕜), (U t).comp j = j.comp (M t)) :
    Q.comp j = j.comp q := by
  ext v
  apply flow_generator_intertwining j U M Q q hU hM v
  filter_upwards [hflow] with t ht
  exact congrArg (fun T : E →L[𝕜] H => T v) ht

section RealKernelEvaluation

variable {S V X : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [RKHS ℝ S X V]

/-- Point evaluation transports an already established derivative of a curve
in the RKHS. The value carrier is any real inner product space, so this does
not select a complex scalar field or exchange a derivative with a limit. -/
-- Review role: BRIDGE | KernelJetTransport.evaluated_real_curve_hasDerivAt
theorem evaluated_real_curve_hasDerivAt (f : ℝ → S) {χ : S} {t : ℝ}
    (hf : HasDerivAt f χ t) (y : X) :
    HasDerivAt (fun s => f s y) (χ y) t := by
  let ev : S →L[ℝ] V := (ContinuousLinearMap.proj y).comp (RKHS.coeCLM ℝ)
  exact ev.hasFDerivAt.comp_hasDerivAt t hf

variable [CompleteSpace S] [CompleteSpace V]

/-- The reproducing property identifies a scalar pairing of the evaluated
response with the same kernel section at the chosen marker `y`. It does not
identify the RKHS vector `χ` with a geometric tangent vector. -/
-- Review role: BRIDGE | KernelJetTransport.paired_real_curve_hasDerivAt
theorem paired_real_curve_hasDerivAt (f : ℝ → S) {χ : S} {t : ℝ}
    (hf : HasDerivAt f χ t) (y : X) (v : V) :
    HasDerivAt (fun s => ⟪v, f s y⟫_ℝ) ⟪RKHS.kerFun S y v, χ⟫_ℝ t := by
  have h := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t
    (evaluated_real_curve_hasDerivAt f hf y)
  simpa only [innerSL_apply_apply, RKHS.kerFun_inner] using h

end RealKernelEvaluation

section ComplexKernelEvaluation

variable {S X : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [CompleteSpace S] [RKHS ℂ S X ℂ] [NormedSpace ℝ S]
    [hTower : IsScalarTower ℝ ℂ S]
include hTower

/-- For a complex scalar RKHS the evaluated real-parameter response is the
inner product with `k_y` in its first slot. Differentiating `k_(p t)` in this
formula varies the second slot of the scalar kernel. -/
-- Review role: BRIDGE | KernelJetTransport.evaluated_curve_hasDerivAt
theorem evaluated_curve_hasDerivAt (f : ℝ → S) {χ : S} {t : ℝ}
    (hf : HasDerivAt f χ t) (y : X) :
    HasDerivAt (fun s => f s y) ⟪RKHS.kerFun S y 1, χ⟫_ℂ t := by
  letI : LinearMap.CompatibleSMul S ℂ ℝ ℂ :=
    LinearMap.IsScalarTower.compatibleSMul
  let ev : S →L[ℂ] ℂ := (ContinuousLinearMap.proj y).comp (RKHS.coeCLM ℂ)
  let evR : S →L[ℝ] ℂ :=
    { toFun := ev
      map_add' := ev.map_add
      map_smul' := fun c v => ev.map_smul_of_tower c v
      cont := ev.continuous }
  have h := evR.hasFDerivAt.comp_hasDerivAt t hf
  simpa [evR, ev] using h

/-- Varying the first kernel argument conjugates the previous response.
For `K(p t, 1/2)` the section paired with the derivative is `k_(1/2)`,
not `k_0`. The section-vector derivative remains an explicit premise. -/
-- Review role: BRIDGE | KernelJetTransport.kernel_curve_first_slot_hasDerivAt
theorem kernel_curve_first_slot_hasDerivAt (p : ℝ → X) {χ : S} {t : ℝ}
    (hp : HasDerivAt (fun s => RKHS.kerFun S (p s) 1) χ t) (y : X) :
    HasDerivAt (fun s => RKHS.kernel S (p s) y 1) ⟪χ, RKHS.kerFun S y 1⟫_ℂ t := by
  have h := (evaluated_curve_hasDerivAt (fun s => RKHS.kerFun S (p s) 1) hp y).star
  have heq : (fun s => star (RKHS.kerFun S (p s) 1 y)) =
      (fun s => RKHS.kernel S (p s) y 1) := by
    funext s
    rw [← show ⟪RKHS.kerFun S y 1, RKHS.kerFun S (p s) 1⟫_ℂ =
      RKHS.kerFun S (p s) 1 y by
      simp only [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one]]
    rw [show star ⟪RKHS.kerFun S y 1, RKHS.kerFun S (p s) 1⟫_ℂ =
      ⟪RKHS.kerFun S (p s) 1, RKHS.kerFun S y 1⟫_ℂ from inner_conj_symm _ _]
    simp only [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one, RKHS.kerFun_apply]
  rw [heq] at h
  simpa only [show star ⟪RKHS.kerFun S y 1, χ⟫_ℂ =
    ⟪χ, RKHS.kerFun S y 1⟫_ℂ from inner_conj_symm _ _] using h

/-- If the chosen marker is a normalized origin, its pairing with every
section-curve derivative vanishes. Origin normalization therefore cannot
by itself supply the nonzero response at a different fixed marker. -/
-- Review role: BRIDGE | KernelJetTransport.kernel_curve_derivative_zero_of_normalized_column
theorem kernel_curve_derivative_zero_of_normalized_column (p : ℝ → X) {χ : S} {t : ℝ}
    (hp : HasDerivAt (fun s => RKHS.kerFun S (p s) 1) χ t) (y : X)
    (hnormalized : ∀ᶠ s in 𝓝 t, RKHS.kernel S (p s) y 1 = 1) :
    ⟪χ, RKHS.kerFun S y 1⟫_ℂ = 0 := by
  exact (kernel_curve_first_slot_hasDerivAt p hp y).unique
    ((hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq hnormalized)

end ComplexKernelEvaluation

end Drk.DRK.KernelJetTransport
