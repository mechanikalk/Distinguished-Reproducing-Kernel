-- Review setup: SUPPORT | connections using the same actual closure action
import Drk.Papers.NoFreeParameters.KernelGeometryBridge
import Drk.Papers.NoFreeParameters.RecursiveDefectSelection

/-!
Remove independent recurrence and regularity inputs where the existing
definitions or a verified actual action already supply them. This module
does not infer a determinant return law, primitive channel or dimension bound.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ClosureConnections

open Drk.DRK Drk.DRK.RecursiveResponse Filter Topology

section Presentations

variable {Kernel State I : Type*} [Zero Kernel]
    [TopologicalSpace (Kernel × State)] [T2Space (Kernel × State)]

/-- C4's common limit identifies the actual output from the calculated limit
of ONE already allowed presentation. No new presentation is inserted and no
action formula, exactness, response or dimension is supplied separately. -/
-- Review role: BRIDGE | ClosureConnections.action_of_presentation_limit
theorem action_of_presentation_limit
    (A : Analytic.Presentations State (Kernel × State) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    {s : State} (hs : P.WellDefined s) (p : A.presentation s)
    {output : Kernel × State} (hcalc : Tendsto (A.value s p) l (𝓝 output)) :
    P.action s = some output := by
  obtain ⟨y, hy⟩ := hs
  have he : y = output := tendsto_nhds_unique (((hreal s y).mp hy) p) hcalc
  simpa only [he] using hy

/-- A single calculated presentation at any actual future event identifies
that output. Recursive admission supplies its well-definedness. -/
-- Review role: BRIDGE | ClosureConnections.future_action_of_presentation_limit
theorem future_action_of_presentation_limit [Zero State]
    (A : Analytic.Presentations State (Kernel × State) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {s : State} (hs : D.admitted s) (j : ℕ) (p : A.presentation (orbit P j s))
    {output : Kernel × State}
    (hcalc : Tendsto (A.value (orbit P j s) p) l (𝓝 output)) :
    P.action (orbit P j s) = some output :=
  action_of_presentation_limit A l P hreal (D.wellDefined (orbit_admitted P D B hs j))
    p hcalc

/-- One future presentation with a defective calculated kernel readout
excludes admission. The actual-output equation is obtained from C4, rather
than assumed; the whole successor remains unrestricted. -/
-- Review role: BRIDGE | ClosureConnections.future_presentation_defect_excludes_admission
theorem future_presentation_defect_excludes_admission [Zero State] {Value : Type*}
    (A : Analytic.Presentations State (Kernel × State) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch) (readout : Kernel → Value)
    {s next : State} {k : Kernel} (j : ℕ) (p : A.presentation (orbit P j s))
    (hcalc : Tendsto (A.value (orbit P j s) p) l (𝓝 (k, next)))
    (hdefect : readout k ≠ readout P.kernel) : ¬ D.admitted s := by
  intro hs
  have hout := future_action_of_presentation_limit A l P hreal D B hs j p hcalc
  exact RecursiveDefectSelection.future_output_defect_excludes_admission
    P D B readout j hout hdefect hs

end Presentations

section Recursion

variable {Kernel E : Type*} [Zero Kernel]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The response cocycle follows by induction from its definition. Admission,
differentiability and branch existence are not needed for this identity. -/
-- Review role: SUPPORT | ClosureConnections.transport_cocycle
theorem transport_cocycle (P : ClosureProposal Kernel E)
    (s : E) (m n : ℕ) :
    transport P (m + n) s =
      (transport P m (orbit P n s)).comp (transport P n s) := by
  induction m with
  | zero => simp [transport]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [transport]
    rw [ih]
    have ho : orbit P (m + n) s = orbit P m (orbit P n s) :=
      Function.iterate_add_apply P.successor m n s
    rw [ho, ContinuousLinearMap.comp_assoc]

omit [NormedSpace ℝ E] in
/-- Base verification and preservation by the actual successor replace a
separately supplied assertion at every recursive step. The preservation law
must itself be proved; induction does not manufacture that law. -/
-- Review role: SUPPORT | ClosureConnections.orbit_property_of_step
theorem orbit_property_of_step (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (R : E → Prop) (hstep : ∀ x, D.admitted x → R x → R (P.successor x))
    {s : E} (hs : D.admitted s) (hbase : R s) (n : ℕ) : R (orbit P n s) := by
  induction n with
  | zero => exact hbase
  | succ n ih =>
    change R ((P.successor)^[n + 1] s)
    rw [Function.iterate_succ_apply']
    exact hstep _ (orbit_admitted P D B hs n) ih

/-- A verified linear action only on admitted states suffices to
differentiate its actual iterates along admitted curves. No ambient open
domain or ambient differentiability of the totalized successor is required. -/
-- Review role: BRIDGE | ClosureConnections.admitted_orbit_curve_of_linear_action
theorem admitted_orbit_curve_of_linear_action (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch) (T : E →L[ℝ] E)
    (hact : ∀ x, D.admitted x → P.action x = some (P.kernel, T x))
    {γ : ℝ → E} {v : E} (hγ : HasDerivAt γ v 0)
    (hadm : ∀ᶠ t in 𝓝 0, D.admitted (γ t)) (n : ℕ) :
    HasDerivAt (fun t => orbit P n (γ t)) ((T : E → E)^[n] v) 0 := by
  induction n with
  | zero => simpa [orbit] using hγ
  | succ n ih =>
    have hd := T.hasFDerivAt.comp_hasDerivAt 0 ih
    rw [Function.iterate_succ_apply']
    apply hd.congr_of_eventuallyEq
    filter_upwards [hadm] with t ht
    change orbit P (n + 1) (γ t) = T (orbit P n (γ t))
    change (P.successor)^[n + 1] (γ t) = T (orbit P n (γ t))
    rw [Function.iterate_succ_apply']
    exact P.successor_of_output (hact _ (orbit_admitted P D B ht n))

/-- Calculate one allowed presentation on each admitted input instead of
supplying an action identity. C4 identifies the actual linear update, and
the existing recurrence theorem differentiates its admitted curves. The
computed limits remain construction calculations, not new datum clauses. -/
-- Review role: BRIDGE | ClosureConnections.admitted_orbit_curve_of_presentation_limits
theorem admitted_orbit_curve_of_presentation_limits {I : Type*}
    [TopologicalSpace (Kernel × E)] [T2Space (Kernel × E)]
    (A : Analytic.Presentations E (Kernel × E) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel E) (hreal : Analytic.Realizes A l P)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch) (T : E →L[ℝ] E)
    (hcalc : ∀ x, D.admitted x → ∃ p : A.presentation x,
      Tendsto (A.value x p) l (𝓝 (P.kernel, T x)))
    {γ : ℝ → E} {v : E} (hγ : HasDerivAt γ v 0)
    (hadm : ∀ᶠ t in 𝓝 0, D.admitted (γ t)) (n : ℕ) :
    HasDerivAt (fun t => orbit P n (γ t)) ((T : E → E)^[n] v) 0 := by
  apply admitted_orbit_curve_of_linear_action P D B T ?_ hγ hadm n
  intro x hx
  obtain ⟨p, hp⟩ := hcalc x hx
  exact action_of_presentation_limit A l P hreal (D.wellDefined hx) p hp

/-- The derivative calculated on that admitted curve is admitted again at
every produced state. It is not an independently chosen response. -/
-- Review role: BRIDGE | ClosureConnections.admitted_variation_iterate_of_linear_action
theorem admitted_variation_iterate_of_linear_action (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch) (T : E →L[ℝ] E)
    (hact : ∀ x, D.admitted x → P.action x = some (P.kernel, T x))
    {s v : E} (hv : AdmittedVariation P D s v) (n : ℕ) :
    AdmittedVariation P D (orbit P n s) ((T : E → E)^[n] v) := by
  obtain ⟨γ, hγ, hd, hadm⟩ := hv
  refine ⟨fun t => orbit P n (γ t), congrArg (orbit P n) hγ,
    admitted_orbit_curve_of_linear_action P D B T hact hd hadm n, ?_⟩
  filter_upwards [hadm] with t ht
  exact orbit_admitted P D B ht n

end Recursion

section ActualReturn

variable {Kernel H X : Type*}
    [NormedAddCommGroup Kernel] [NormedSpace ℝ Kernel]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v

omit [NormedSpace ℝ Kernel] in
/-- The exact branch and the existing same-kernel Gram formula establish
kernel return by the supplied transport. It is not another independent input. -/
-- Review role: BRIDGE | ClosureConnections.transport_return_of_actual_gram
theorem transport_return_of_actual_gram
    (P : ClosureProposal Kernel H) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (realization : KernelRealization P H X) (T : H →L[ℂ] H)
    {s : H} (hs : D.admitted s)
    (hgram : ∀ z w, realization.evaluate (ReturnBalance.kernelReturn P s) z w =
      inner ℂ (T (realization.sectionAt z)) (T (realization.sectionAt w))) :
    KernelTransport.ReturnsKernel T := by
  intro z w
  dsimp only [KernelRealization.sectionAt] at hgram
  rw [← hgram z w,
    ReturnBalance.kernelReturn_of_output P (produced_transition P D B hs).2.1]
  exact realization.maintained z w

omit [NormedSpace ℝ Kernel] in
/-- The actual local linear action supplies regularity; exact Gram return
supplies its local metric preservation. No scalar classification, independent
metric premise, or separately chosen whole-state update is used. -/
-- Review role: BRIDGE | ClosureConnections.local_geometry_of_actual_gram
theorem local_geometry_of_actual_gram
    (P : ClosureProposal Kernel H) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (realization : KernelRealization P H X) (T : H →L[ℂ] H)
    {s : H} (hs : D.admitted s)
    (hact : ∀ᶠ y in 𝓝 s, P.action y = some (P.kernel, T y))
    (hgram : ∀ z w, realization.evaluate (ReturnBalance.kernelReturn P s) z w =
      inner ℂ (T (realization.sectionAt z)) (T (realization.sectionAt w))) :
    HasFDerivAt P.successor (T.restrictScalars ℝ) s ∧
      ∀ᶠ y in 𝓝 s, ‖P.successor y - P.successor s‖ = ‖y - s‖ := by
  refine ⟨WholeStateResponse.hasResponse_of_local_action P hact
    (T.restrictScalars ℝ).hasFDerivAt, ?_⟩
  have hreturn := transport_return_of_actual_gram P D B realization T hs hgram
  have hbase := P.successor_of_output hact.self_of_nhds
  filter_upwards [hact] with y hy
  rw [P.successor_of_output hy, hbase, ← map_sub]
  exact KernelTransport.norm_preserved T hreturn (y - s)

/-- Specialize the existing joint recursive theorem to its verified local
two-term action on H. The same hact and hgram discharge hdiff and hmetric.
The actual joint formula, generator/phase identification and nonzero phase
response remain explicit realization calculations. No C7 or determinant
identification is introduced or inferred here. -/
-- Review role: BRIDGE | ClosureConnections.joint_recursive_consequences_of_local_action
theorem joint_recursive_consequences_of_local_action
    {I : Type*}
    (P : ClosureProposal Kernel H) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (presentations : Analytic.Presentations H (Kernel × H) I) (l : Filter I)
    (hanalytic : Analytic.Realizes presentations l P)
    (realization : KernelRealization P H X)
    (horizontal : H → H) (phase : H → ℝ) (joint : H × ℝ → Kernel)
    (dH : H → H →L[ℝ] H) (dV : H → H →L[ℝ] ℝ)
    (dJoint : H → H × ℝ →L[ℝ] Kernel)
    (hformula : ∀ x, D.admitted x →
      ReturnBalance.kernelReturn P x = joint (horizontal x, phase x))
    (hH : ∀ x, D.admitted x → HasFDerivAt horizontal (dH x) x)
    (hV : ∀ x, D.admitted x → HasFDerivAt phase (dV x) x)
    (hJoint : ∀ x, D.admitted x →
      HasFDerivAt joint (dJoint x) (horizontal x, phase x))
    (U : H → ℝ → H →L[ℂ] H) (Q : H → H →L[ℂ] H) (u : H → H)
    (hzero : ∀ x, D.admitted x → U x 0 = 1)
    (hderiv : ∀ x, D.admitted x → ∀ v : H,
      HasDerivAt (fun t => U x t v) (Q x v) 0)
    (hflow : ∀ x, D.admitted x →
      ∀ᶠ t in 𝓝 (0 : ℝ), KernelTransport.ReturnsKernel (U x t))
    (a b : H → ℝ) (hb : ∀ x, D.admitted x → b x ≠ 0)
    (hact : ∀ x, D.admitted x → ∀ᶠ y in 𝓝 x,
      P.action y = some (P.kernel, ReturnInvariant.twoTerm (Q x) (a x) (b x) y))
    (hgram : ∀ x, D.admitted x → ∀ z w,
      realization.evaluate (ReturnBalance.kernelReturn P x) z w =
        inner ℂ (ReturnInvariant.twoTerm (Q x) (a x) (b x) (realization.sectionAt z))
          (ReturnInvariant.twoTerm (Q x) (a x) (b x) (realization.sectionAt w)))
    {s v : H} (hv : AdmittedVariation P D s v)
    (hidentify : ∀ n,
      dH (orbit P n s) (transport P n s v) = Q (orbit P n s) (u (orbit P n s)))
    (hphase : ∀ n,
      dJoint (orbit P n s) (0, dV (orbit P n s) (transport P n s v)) ≠ 0) :
    ∀ n, let x := orbit P n s
      let y := orbit P (n + 1) s
      let w := transport P n s v
      P.action x = some (P.kernel, y) ∧
      presentations.StableAt l x (P.kernel, y) ∧
      ((0, transport P (n + 1) s v) ∈
        ProducedResponse.responseSet P D (WholeStateResponse.realizedPair P) x ∧
        AdmittedVariation P D y (transport P (n + 1) s v)) ∧
      ‖w‖ = ‖v‖ ∧
      (dJoint x (dH x w, 0) + dJoint x (0, dV x w) = 0) ∧
      ConjunctiveReturn.ScalarConclusions (Q x) (u x) (a x) (b x) := by
  have hgeometry := fun x hx => local_geometry_of_actual_gram P D B realization
    (ReturnInvariant.twoTerm (Q x) (a x) (b x)) hx (hact x hx) (hgram x hx)
  exact ConjunctiveReturn.joint_recursive_consequences P D B presentations l hanalytic
    realization (fun x hx => (hgeometry x hx).1.differentiableAt)
    (fun x hx => (hgeometry x hx).2) horizontal phase joint dH dV dJoint
    hformula hH hV hJoint U Q u hzero hderiv hflow a b hb hgram hv hidentify hphase

end ActualReturn

section NonzeroKernel

variable {X State : Type*}

/-- In the scalar-kernel constructor, the datum's nonzero kernel already
supplies a nonzero evaluation. No second nonvanishing premise is needed. -/
-- Review role: BRIDGE | ClosureConnections.scalar_kernel_has_nonzero_value
theorem scalar_kernel_has_nonzero_value
    (P : ClosureProposal (X → X → ℂ) State) :
    ∃ z w : X, P.kernel z w ≠ 0 := by
  by_contra h
  push Not at h
  apply P.kernel_ne_zero
  funext z w
  exact h z w

/-- A complex-linear scalar map is determined by its value at one. Thus the
canonical operator-valued kernel also inherits nonzero evaluation directly
from the datum. No faithfulness axiom for an arbitrary evaluator is used. -/
-- Review role: BRIDGE | ClosureConnections.operator_kernel_has_nonzero_value
theorem operator_kernel_has_nonzero_value
    (P : ClosureProposal (Matrix X X (ℂ →L[ℂ] ℂ)) State) :
    ∃ z w : X, P.kernel z w 1 ≠ 0 := by
  by_contra h
  push Not at h
  apply P.kernel_ne_zero
  funext z w
  apply ContinuousLinearMap.ext
  intro c
  change P.kernel z w c = 0
  calc
    P.kernel z w c = P.kernel z w (c • (1 : ℂ)) := by simp
    _ = c • P.kernel z w 1 := map_smul (P.kernel z w) c 1
    _ = 0 := by rw [h z w, smul_zero]

/-- For the existing positive-kernel RKHS construction, the datum supplies
the nonzero section and phase tangent. Admission of this phase curve and
its identification with the actual joint-return contribution are separate
claims; neither is inferred from section nonvanishing. -/
-- Review role: BRIDGE | ClosureConnections.generated_kernel_phase_from_datum
theorem generated_kernel_phase_from_datum
    (P : ClosureProposal (Matrix X X (ℂ →L[ℂ] ℂ)) State) [Fact P.kernel.PosSemidef] :
    ∃ w : X, RKHS.kerFun (RKHS.OfKernel P.kernel) w 1 ≠ 0 ∧
      HasDerivAt (PhaseResponse.orbit (RKHS.kerFun (RKHS.OfKernel P.kernel) w 1))
        (Complex.I • RKHS.kerFun (RKHS.OfKernel P.kernel) w 1) 0 ∧
      Complex.I • RKHS.kerFun (RKHS.OfKernel P.kernel) w 1 ≠ 0 ∧
      Module.finrank ℝ (PhaseResponse.phaseLine
        (RKHS.kerFun (RKHS.OfKernel P.kernel) w 1)) = 1 :=
  PhaseResponse.generated_kernel_supplies_phase P.kernel
    (operator_kernel_has_nonzero_value P)

end NonzeroKernel
end Drk.FPL.ClosureConnections
