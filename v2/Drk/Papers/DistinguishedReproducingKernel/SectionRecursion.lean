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
theorem orbit_eq_of_idempotent (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain)
    (hid : ∀ x, producedState P (producedState P x) = producedState P x)
    {s : E} (hs : D.admitted s) (n : ℕ) : orbit P n s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit, Function.iterate_succ_apply']
    change producedState P (orbit P n s) = s
    rw [ih]
    exact admitted_fixed_of_idempotent P D hid hs

/-- Differentiate the fixed-state identity only along an admitted curve.
This applies to lower-dimensional admitted families, not just open charts. -/
theorem response_fixes_admitted_variation (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain)
    (hid : ∀ x, producedState P (producedState P x) = producedState P x)
    {s v : E} (hdiff : DifferentiableAt ℝ (producedState P) s)
    (hv : AdmittedVariation P D s v) : response P s v = v := by
  obtain ⟨γ, hγ, hderiv, hadm⟩ := hv
  have heq : (fun t => producedState P (γ t)) =ᶠ[𝓝 0] γ := by
    filter_upwards [hadm] with t ht
    exact admitted_fixed_of_idempotent P D hid ht
  have hf := hdiff.hasFDerivAt
  rw [← hγ] at hf
  have hcomp := hf.comp_hasDerivAt 0 hderiv
  have hfixed := hderiv.congr_of_eventuallyEq heq
  simpa only [hγ] using hcomp.unique hfixed

/-- Recursive transport preserves every admitted variation exactly. -/
theorem transport_fixes_admitted_variation (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain)
    (hid : ∀ x, producedState P (producedState P x) = producedState P x)
    {s v : E} (hdiff : DifferentiableAt ℝ (producedState P) s)
    (hv : AdmittedVariation P D s v) (n : ℕ) : transport P n s v = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change response P (orbit P n s) (transport P n s v) = v
    rw [orbit_eq_of_idempotent P D hid hv.admitted, ih]
    exact response_fixes_admitted_variation P D hid hdiff hv

/-- Any state-dependent test of the SAME transported variation repeats its
initial value. This includes the coupled horizontal/real-phase sum. -/
theorem recursive_test_eq_initial {G : Type*} (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain)
    (hid : ∀ x, producedState P (producedState P x) = producedState P x)
    {s v : E} (hdiff : DifferentiableAt ℝ (producedState P) s)
    (hv : AdmittedVariation P D s v) (test : E → E → G) (n : ℕ) :
    test (orbit P n s) (transport P n s v) = test s v := by
  rw [orbit_eq_of_idempotent P D hid hv.admitted,
    transport_fixes_admitted_variation P D hid hdiff hv]

/-- The future-detection premise of recursive exhaustion reduces to detection
at the initial state for this class of produced-state actions. -/
theorem future_detection_iff_initial {G : Type*} [Zero G]
    (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (hid : ∀ x, producedState P (producedState P x) = producedState P x)
    {s v : E} (hdiff : DifferentiableAt ℝ (producedState P) s)
    (hv : AdmittedVariation P D s v) (test : E → E → G) :
    (∃ n, test (orbit P n s) (transport P n s v) ≠ 0) ↔ test s v ≠ 0 := by
  simp only [recursive_test_eq_initial P D hid hdiff hv test, exists_const]

section LinearSection

variable (P : ClosureProposal Kernel E) (T : E →L[ℝ] E)
    (hact : ∀ x, P.action x = some (P.kernel, T x))

include hact

/-- Calculate the produced coefficient from the source action formula. -/
theorem section_producedState (x : E) : producedState P x = T x :=
  producedState_of_output P (hact x)

theorem section_hasFDerivAt (s : E) : HasFDerivAt (producedState P) T s :=
  hasResponse_of_local_action P (Eventually.of_forall hact) T.hasFDerivAt

/-- The ambient derivative is the projection, not the identity on the ambient
space. Its restriction to admitted variations is the identity. -/
theorem section_response (s : E) : response P s = T :=
  (section_hasFDerivAt P T hact s).fderiv

theorem section_idempotent (hid : ∀ x, T (T x) = T x) (x : E) :
    producedState P (producedState P x) = producedState P x := by
  simp only [section_producedState P T hact, hid]

/-- After at least one event the ambient transported derivative is T. -/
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
theorem section_return_derivative (P : ClosureProposal K E) (T : E →L[ℝ] E)
    (hact : ∀ x, P.action x = some (P.kernel, T x)) (s : E) :
    fderiv ℝ (kernelReturn P) s = 0 := by
  apply HasFDerivAt.fderiv
  apply return_hasFDerivAt_zero
  exact Eventually.of_forall (fun x => ⟨T x, hact x⟩)

/-- The actual returned-kernel tests for this candidate exclude no ambient
direction at any iterate. Admission and proper carriage are separate tests. -/
theorem section_return_constraintSpace (P : ClosureProposal K E) (T : E →L[ℝ] E)
    (hact : ∀ x, P.action x = some (P.kernel, T x)) (s : E) :
    recursiveConstraintSpace P (fderiv ℝ (kernelReturn P)) s = ⊤ := by
  ext v
  simp [recursiveConstraintSpace, section_return_derivative P T hact]

end KernelReturn
end Drk.DRK.SectionRecursion
