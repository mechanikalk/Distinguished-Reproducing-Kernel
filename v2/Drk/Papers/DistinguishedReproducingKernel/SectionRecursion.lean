-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.DistinguishedReproducingKernel.RecursiveResponse

/-!
Calculate recursion for the explicit section-state candidate in the working
FPL manuscript: `(K,a) ↦ (K,(K,T a))`, where T is the section projection.
The fixed carried K is suppressed in the coefficient chart.

Theorems about an arbitrary idempotent produced-state action come first.
Predecessors force admitted states to be fixed, and differentiation along
admitted curves forces every admitted variation to be fixed as well. This
does not need an open admitted domain. Thus every repeated coupled test on
such a variation equals its initial test.

For the actual section formula we also calculate the ambient response and
the full intersection of recursive linear constraints. These are consequences
of that formula, not a construction of intrinsic DRK proper carriage, C3,
or the complete C5–C7 response. No DRK counterexample is asserted.
-/

noncomputable section
namespace Drk.DRK.SectionRecursion

open Filter Topology WholeStateResponse RecursiveResponse ReturnBalance

variable {Kernel E : Type*} [Zero Kernel]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Both forward closure and predecessors for an idempotent map are equivalent
to being a subset of its fixed points. They do not choose that subset. -/
-- Review role: DIAGNOSTIC | SectionRecursion.recursive_domain_iff_fixed
theorem recursive_domain_iff_fixed {f : E → E}
    (hid : ∀ x, f (f x) = f x) (S : Set E) :
    f '' S = S ↔ ∀ x ∈ S, f x = x := by
  constructor
  · intro h x hx
    obtain ⟨p, _, hp⟩ := h.symm ▸ hx
    rw [← hp]
    exact hid p
  · intro h
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa only [h p hp] using hp
    · intro hx
      exact ⟨x, hx, h x hx⟩

omit [NormedSpace ℝ E] in
/-- All future states in this candidate equal the admitted initial state. -/
-- Review role: DIAGNOSTIC | SectionRecursion.orbit_eq_of_idempotent
theorem orbit_eq_of_idempotent (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain)
    (hid : ∀ x, P.successor (P.successor x) = P.successor x)
    {s : E} (hs : D.admitted s) (n : ℕ) : orbit P n s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit, Function.iterate_succ_apply']
    change P.successor (orbit P n s) = s
    rw [ih]
    exact admitted_fixed_of_idempotent P D hid hs

/-- Differentiate the fixed-state identity only along an admitted curve.
This applies to lower-dimensional admitted families, not just open charts. -/
-- Review role: DIAGNOSTIC | SectionRecursion.response_fixes_admitted_variation
theorem response_fixes_admitted_variation (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain)
    (hid : ∀ x, P.successor (P.successor x) = P.successor x)
    {s v : E} (hdiff : DifferentiableAt ℝ (P.successor) s)
    (hv : AdmittedVariation P D s v) : response P s v = v := by
  obtain ⟨γ, hγ, hderiv, hadm⟩ := hv
  have heq : (fun t => P.successor (γ t)) =ᶠ[𝓝 0] γ := by
    filter_upwards [hadm] with t ht
    exact admitted_fixed_of_idempotent P D hid ht
  have hf := hdiff.hasFDerivAt
  rw [← hγ] at hf
  have hcomp := hf.comp_hasDerivAt 0 hderiv
  have hfixed := hderiv.congr_of_eventuallyEq heq
  simpa only [hγ] using hcomp.unique hfixed

/-- Recursive transport preserves every admitted variation exactly. -/
-- Review role: DIAGNOSTIC | SectionRecursion.transport_fixes_admitted_variation
theorem transport_fixes_admitted_variation (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain)
    (hid : ∀ x, P.successor (P.successor x) = P.successor x)
    {s v : E} (hdiff : DifferentiableAt ℝ (P.successor) s)
    (hv : AdmittedVariation P D s v) (n : ℕ) : transport P n s v = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change response P (orbit P n s) (transport P n s v) = v
    rw [orbit_eq_of_idempotent P D hid hv.admitted, ih]
    exact response_fixes_admitted_variation P D hid hdiff hv

/-- Any state-dependent test of the SAME transported variation repeats its
initial value. This includes the coupled horizontal/real-phase sum. -/
-- Review role: DIAGNOSTIC | SectionRecursion.recursive_test_eq_initial
theorem recursive_test_eq_initial {G : Type*} (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain)
    (hid : ∀ x, P.successor (P.successor x) = P.successor x)
    {s v : E} (hdiff : DifferentiableAt ℝ (P.successor) s)
    (hv : AdmittedVariation P D s v) (test : E → E → G) (n : ℕ) :
    test (orbit P n s) (transport P n s v) = test s v := by
  rw [orbit_eq_of_idempotent P D hid hv.admitted,
    transport_fixes_admitted_variation P D hid hdiff hv]

/-- The future-detection premise of recursive exhaustion reduces to detection
at the initial state for this class of produced-state actions. -/
-- Review role: DIAGNOSTIC | SectionRecursion.future_detection_iff_initial
theorem future_detection_iff_initial {G : Type*} [Zero G]
    (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (hid : ∀ x, P.successor (P.successor x) = P.successor x)
    {s v : E} (hdiff : DifferentiableAt ℝ (P.successor) s)
    (hv : AdmittedVariation P D s v) (test : E → E → G) :
    (∃ n, test (orbit P n s) (transport P n s v) ≠ 0) ↔ test s v ≠ 0 := by
  simp only [recursive_test_eq_initial P D hid hdiff hv test, exists_const]

section LinearSection

variable (P : ClosureProposal Kernel E) (T : E →L[ℝ] E)
    (hact : ∀ x, P.action x = some (P.kernel, T x))

include hact

/-- Calculate the produced coefficient from the source action formula. -/
-- Review role: DIAGNOSTIC | SectionRecursion.section_producedState
theorem section_producedState (x : E) : P.successor x = T x :=
  P.successor_of_output (hact x)

-- Review role: DIAGNOSTIC | SectionRecursion.section_hasFDerivAt
theorem section_hasFDerivAt (s : E) : HasFDerivAt (P.successor) T s :=
  hasResponse_of_local_action P (Eventually.of_forall hact) T.hasFDerivAt

/-- The ambient derivative is the projection, not the identity on the ambient
space. Its restriction to admitted variations is the identity. -/
-- Review role: DIAGNOSTIC | SectionRecursion.section_response
theorem section_response (s : E) : response P s = T :=
  (section_hasFDerivAt P T hact s).fderiv

-- Review role: DIAGNOSTIC | SectionRecursion.section_idempotent
theorem section_idempotent (hid : ∀ x, T (T x) = T x) (x : E) :
    P.successor (P.successor x) = P.successor x := by
  simp only [section_producedState P T hact, hid]

/-- After at least one event the ambient transported derivative is T. -/
-- Review role: DIAGNOSTIC | SectionRecursion.section_transport_succ
theorem section_transport_succ (hid : ∀ x, T (T x) = T x) (s v : E) (n : ℕ) :
    transport P (n + 1) s v = T v := by
  induction n with
  | zero => simp [transport, section_response P T hact]
  | succ n ih =>
    change response P (orbit P (n + 1) s) (transport P (n + 1) s v) = T v
    rw [section_response P T hact, ih, hid]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Compute the entire infinite intersection for the section action at an
admitted state. No future-detection or channel-exhaustion premise is used. -/
-- Review role: DIAGNOSTIC | SectionRecursion.section_constraintSpace
theorem section_constraintSpace (D : P.AdmittedDomain)
    (hid : ∀ x, T (T x) = T x) {s : E} (hs : D.admitted s)
    (C : E → E →L[ℝ] G) :
    recursiveConstraintSpace P C s =
      LinearMap.ker (C s).toLinearMap ⊓
      LinearMap.ker ((C s).comp T).toLinearMap := by
  ext v
  simp only [recursiveConstraintSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Submodule.mem_inf]
  have horbit := orbit_eq_of_idempotent P D (section_idempotent P T hact hid) hs
  simp only [horbit]
  constructor
  · intro h
    exact ⟨h 0, by simpa only [section_transport_succ P T hact hid] using h 1⟩
  · rintro ⟨hzero, hstep⟩ n
    cases n with
    | zero => exact hzero
    | succ n => simpa only [section_transport_succ P T hact hid] using hstep

end LinearSection

section KernelReturn

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- In the section formula the returned kernel is constant on the entire
coefficient chart. Its actual derivative is calculated, not postulated. -/
-- Review role: DIAGNOSTIC | SectionRecursion.section_return_derivative
theorem section_return_derivative (P : ClosureProposal K E) (T : E →L[ℝ] E)
    (hact : ∀ x, P.action x = some (P.kernel, T x)) (s : E) :
    fderiv ℝ (kernelReturn P) s = 0 := by
  apply HasFDerivAt.fderiv
  apply return_hasFDerivAt_zero
  exact Eventually.of_forall (fun x => ⟨T x, hact x⟩)

/-- The actual returned-kernel tests for this candidate exclude no ambient
direction at any iterate. Admission and proper carriage are separate tests. -/
-- Review role: DIAGNOSTIC | SectionRecursion.section_return_constraintSpace
theorem section_return_constraintSpace (P : ClosureProposal K E) (T : E →L[ℝ] E)
    (hact : ∀ x, P.action x = some (P.kernel, T x)) (s : E) :
    recursiveConstraintSpace P (fderiv ℝ (kernelReturn P)) s = ⊤ := by
  ext v
  simp [recursiveConstraintSpace, section_return_derivative P T hact]

end KernelReturn
end Drk.DRK.SectionRecursion
