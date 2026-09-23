import Drk.Papers.DistinguishedReproducingKernel.History
import Drk.Papers.DistinguishedReproducingKernel.ReturnBalance

/-!
Recursive reproduction and joint response constraints on the SAME history.

The actual produced state is fed back into the same action. Its derivative
is composed at successive states, never reset to an independently chosen
response. Admitted variations are velocities of curves of admitted states;
the admitted domain need not be open in the ambient whole-state space.

Joint return constraints must annihilate this transported variation at EVERY
subsequent return. A later failure excludes the original variation. The
recursive channel criterion below uses that entire family of constraints;
it does not assume one-step containment or claim intrinsic C5–C7 generation.
-/

noncomputable section
namespace Drk.DRK.RecursiveResponse

open Filter Topology WholeStateResponse ReturnBalance

variable {Kernel E : Type*} [Zero Kernel]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual repeated produced-state update, with the maintained proposal fixed. -/
def orbit (P : ClosureProposal Kernel E) (n : ℕ) (s : E) : E :=
  (producedState P)^[n] s

omit [NormedSpace ℝ E] in
/-- Forward reproduction supplies the actual output and renewed admission together. -/
theorem produced_transition (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) {s : E} (hs : D.admitted s) :
    D.Transition s (producedState P s) := by
  obtain ⟨t, ht⟩ := B.continues hs
  rw [producedState_of_transition D ht]
  exact ht

omit [NormedSpace ℝ E] in
/-- Prior production and renewed output admission give equality, not just
forward invariance, of the admitted set with its produced image. -/
theorem admitted_image_eq (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) :
    producedState P '' {s | D.admitted s} = {s | D.admitted s} := by
  ext s
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (produced_transition P D B hp).2.2
  · intro hs
    obtain ⟨p, hp, hout⟩ := D.prior hs
    exact ⟨p, hp, producedState_of_output P hout⟩

omit [NormedSpace ℝ E] in
theorem orbit_admitted (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) {s : E} (hs : D.admitted s) (n : ℕ) :
    D.admitted (orbit P n s) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [orbit, Function.iterate_succ_apply']
    exact (produced_transition P D B ih).2.2

omit [NormedSpace ℝ E] in
/-- Every recursive event returns the same K and its actual next state. -/
theorem orbit_output (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) {s : E} (hs : D.admitted s) (n : ℕ) :
    P.action (orbit P n s) = some (P.kernel, orbit P (n + 1) s) := by
  have h := (produced_transition P D B (orbit_admitted P D B hs n)).2.1
  simpa only [orbit, Function.iterate_succ_apply'] using h

omit [NormedSpace ℝ E] in
/-- Connect the recursive update directly to the previously proved histories. -/
theorem orbit_chain (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) {s : E} (hs : D.admitted s) (n : ℕ) :
    D.Chain n s (orbit P n s) := by
  induction n with
  | zero => exact .nil hs
  | succ n ih =>
    apply ih.snoc D
    exact ⟨orbit_admitted P D B hs n, orbit_output P D B hs n,
      orbit_admitted P D B hs (n + 1)⟩

/-- State-dependent response composition along the actual produced history. -/
def transport (P : ClosureProposal Kernel E) : ℕ → E → E →L[ℝ] E
  | 0, _ => ContinuousLinearMap.id ℝ E
  | n + 1, s => (response P (orbit P n s)).comp (transport P n s)

/-- The recursive response is proved to be the derivative of the repeated
whole-state update; a fixed operator power is not assumed. -/
theorem hasFDerivAt_orbit (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (producedState P) s)
    {s : E} (hs : D.admitted s) (n : ℕ) :
    HasFDerivAt (orbit P n) (transport P n s) s := by
  induction n with
  | zero => exact hasFDerivAt_id s
  | succ n ih =>
    have h := (hdiff _ (orbit_admitted P D B hs n)).hasFDerivAt.comp s ih
    convert h using 1
    · funext x
      exact Function.iterate_succ_apply' (producedState P) n x

/-- Cutting a history into two parts gives the same response as composing the
responses of those parts at the correctly updated state. -/
theorem transport_cocycle (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (producedState P) s)
    {s : E} (hs : D.admitted s) (m n : ℕ) :
    transport P (m + n) s =
      (transport P m (orbit P n s)).comp (transport P n s) := by
  have h1 := hasFDerivAt_orbit P D B hdiff hs (m + n)
  have h2 := (hasFDerivAt_orbit P D B hdiff (orbit_admitted P D B hs n) m).comp s
    (hasFDerivAt_orbit P D B hdiff hs n)
  have h2' : HasFDerivAt (orbit P (m + n))
      ((transport P m (orbit P n s)).comp (transport P n s)) s := by
    convert h2 using 1
    funext x
    exact Function.iterate_add_apply (producedState P) m n x
  exact h1.unique h2'

/-- Recursion propagates the same maintained response norm. -/
theorem transport_norm (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (producedState P) s)
    (hmetric : ∀ s, D.admitted s → ∀ᶠ x in 𝓝 s,
      ‖producedState P x - producedState P s‖ = ‖x - s‖)
    {s : E} (hs : D.admitted s) (n : ℕ) (v : E) :
    ‖transport P n s v‖ = ‖v‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ‖response P (orbit P n s) (transport P n s v)‖ = ‖v‖
    rw [response_norm_preserved P (hdiff _ (orbit_admitted P D B hs n))
      (hmetric _ (orbit_admitted P D B hs n)), ih]

/-- A nonzero response cannot be projected away at a later recursive event. -/
theorem transport_ne_zero (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (producedState P) s)
    (hmetric : ∀ s, D.admitted s → ∀ᶠ x in 𝓝 s,
      ‖producedState P x - producedState P s‖ = ‖x - s‖)
    {s v : E} (hs : D.admitted s) (hv : v ≠ 0) (n : ℕ) :
    transport P n s v ≠ 0 := by
  intro hz
  have hn := transport_norm P D B hdiff hmetric hs n v
  rw [hz, norm_zero] at hn
  exact hv (norm_eq_zero.mp hn.symm)

/-- A first variation of admitted whole states. No ambient openness or
independently specified tangent subspace is required. -/
def AdmittedVariation (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (s v : E) : Prop :=
  ∃ γ : ℝ → E, γ 0 = s ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, D.admitted (γ t)

theorem AdmittedVariation.admitted {P : ClosureProposal Kernel E}
    {D : P.AdmittedDomain} {s v : E} (h : AdmittedVariation P D s v) : D.admitted s := by
  obtain ⟨γ, hγ, _, hadm⟩ := h
  simpa only [hγ] using hadm.self_of_nhds

/-- Renewed admission carries the SAME variation, differentiated through the
whole update, into an admitted variation at every later state. -/
theorem AdmittedVariation.iterate {P : ClosureProposal Kernel E}
    {D : P.AdmittedDomain} (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (producedState P) s)
    {s v : E} (h : AdmittedVariation P D s v) (n : ℕ) :
    AdmittedVariation P D (orbit P n s) (transport P n s v) := by
  have hs := h.admitted
  obtain ⟨γ, hγ, hderiv, hadm⟩ := h
  refine ⟨fun t => orbit P n (γ t), congrArg (orbit P n) hγ, ?_, ?_⟩
  · have hf := hasFDerivAt_orbit P D B hdiff hs n
    rw [← hγ] at hf
    simpa only [hγ] using hf.comp_hasDerivAt 0 hderiv
  · filter_upwards [hadm] with t ht
    exact orbit_admitted P D B ht n

section Constraint

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A verified return equation along admitted states constrains the tangent,
even when those states form a lower-dimensional set in the whole-state chart. -/
theorem constraint_of_admitted_variation (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) {s v : E} (hv : AdmittedVariation P D s v)
    {g : E → G} {c : G} {T : E →L[ℝ] G}
    (hlevel : ∀ x, D.admitted x → g x = c) (hg : HasFDerivAt g T s) : T v = 0 := by
  obtain ⟨γ, hγ, hderiv, hadm⟩ := hv
  have hc : HasDerivAt (fun t => g (γ t)) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq
    filter_upwards [hadm] with t ht
    exact hlevel _ ht
  have hg' : HasFDerivAt g T (γ 0) := hγ.symm ▸ hg
  exact (hg'.comp_hasDerivAt 0 hderiv).unique hc

/-- Every later return constrains the ORIGINAL variation through its actual
recursive transport. These conditions must hold simultaneously for all n. -/
theorem recursive_constraint (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (producedState P) s)
    {g : E → G} {c : G} (C : E → E →L[ℝ] G)
    (hlevel : ∀ x, D.admitted x → g x = c)
    (hg : ∀ x, D.admitted x → HasFDerivAt g (C x) x)
    {s v : E} (hv : AdmittedVariation P D s v) (n : ℕ) :
    C (orbit P n s) (transport P n s v) = 0 :=
  constraint_of_admitted_variation P D (hv.iterate B hdiff n) hlevel
    (hg _ (orbit_admitted P D B hv.admitted n))

/-- One incompatible FUTURE return suffices to reject a proposed present
admitted variation, even if its first return constraint is satisfied. -/
theorem future_failure_excludes_variation (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (producedState P) s)
    {g : E → G} {c : G} (C : E → E →L[ℝ] G)
    (hlevel : ∀ x, D.admitted x → g x = c)
    (hg : ∀ x, D.admitted x → HasFDerivAt g (C x) x)
    {s v : E} (hfailure : ∃ n, C (orbit P n s) (transport P n s v) ≠ 0) :
    ¬ AdmittedVariation P D s v := by
  intro hv
  obtain ⟨n, hn⟩ := hfailure
  exact hn (recursive_constraint P D B hdiff C hlevel hg hv n)

/-- The full family of recursive return constraints, pulled back to one state. -/
def recursiveConstraintSpace (P : ClosureProposal Kernel E)
    (C : E → E →L[ℝ] G) (s : E) : Submodule ℝ E :=
  ⨅ n : ℕ, LinearMap.ker ((C (orbit P n s)).comp (transport P n s)).toLinearMap

theorem variation_mem_recursiveConstraintSpace (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (producedState P) s)
    {g : E → G} {c : G} (C : E → E →L[ℝ] G)
    (hlevel : ∀ x, D.admitted x → g x = c)
    (hg : ∀ x, D.admitted x → HasFDerivAt g (C x) x)
    {s v : E} (hv : AdmittedVariation P D s v) :
    v ∈ recursiveConstraintSpace P C s := by
  simp only [recursiveConstraintSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  exact recursive_constraint P D B hdiff C hlevel hg hv

/-- A recursive exhaustion route: every admitted direction outside the generated
channel would break some later return. No one-step channel containment, rank
bound or exhaustion premise is used. The future-detection calculation is the
remaining construction obligation, not asserted solely from recursion. -/
theorem exhaustion_of_recursive_constraints (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (producedState P) s)
    {g : E → G} {c : G} (C : E → E →L[ℝ] G)
    (hlevel : ∀ x, D.admitted x → g x = c)
    (hg : ∀ x, D.admitted x → HasFDerivAt g (C x) x)
    (s : E) (V L : Submodule ℝ E) (hLV : L ≤ V)
    (hvariations : ∀ v ∈ V, AdmittedVariation P D s v)
    (hdetect : ∀ v ∈ V, v ∉ L →
      ∃ n, C (orbit P n s) (transport P n s v) ≠ 0) : V = L := by
  apply le_antisymm _ hLV
  intro v hv
  by_contra hnot
  exact future_failure_excludes_variation P D B hdiff C hlevel hg
    (hdetect v hv hnot) (hvariations v hv)

end Constraint

section Coupled

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Horizontal and real-phase constraints are evaluated together on the SAME
transported variation, at every actual produced state. The local formula is
required only on admitted states, not on an open ambient admitted chart. -/
theorem recursive_balance (P : ClosureProposal K E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (producedState P) s)
    {horizontal : E → H} {phase : E → ℝ} {joint : H × ℝ → K}
    (dH : E → E →L[ℝ] H) (dV : E → E →L[ℝ] ℝ)
    (dJoint : E → H × ℝ →L[ℝ] K)
    (hformula : ∀ x, D.admitted x → kernelReturn P x = joint (horizontal x, phase x))
    (hH : ∀ x, D.admitted x → HasFDerivAt horizontal (dH x) x)
    (hV : ∀ x, D.admitted x → HasFDerivAt phase (dV x) x)
    (hJoint : ∀ x, D.admitted x → HasFDerivAt joint (dJoint x) (horizontal x, phase x))
    {s v : E} (hv : AdmittedVariation P D s v) (n : ℕ) :
    let x := orbit P n s
    let w := transport P n s v
    dJoint x (dH x w, 0) + dJoint x (0, dV x w) = 0 := by
  have hlevel : ∀ x, D.admitted x → joint (horizontal x, phase x) = P.kernel := by
    intro x hx
    rw [← hformula x hx]
    exact kernelReturn_of_output P (produced_transition P D B hx).2.1
  have hg : ∀ x, D.admitted x → HasFDerivAt
      (fun y => joint (horizontal y, phase y)) ((dJoint x).comp ((dH x).prod (dV x))) x := by
    intro x hx
    exact (hJoint x hx).comp x ((hH x hx).prodMk (hV x hx))
  have h := recursive_constraint P D B hdiff
    (fun x => (dJoint x).comp ((dH x).prod (dV x))) hlevel hg hv n
  simpa only [← map_add, Prod.mk_add_mk, add_zero, zero_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using h

omit [NormedSpace ℝ K] in
/-- Within a balanced return the two contributions are mutually nonzero or
mutually zero. This does not identify the distinct horizontal and phase spaces. -/
theorem balanced_contributions_nonzero_iff {a b : K} (h : a + b = 0) :
    a ≠ 0 ↔ b ≠ 0 := by
  constructor
  · exact horizontal_nonzero_of_balance (by rwa [add_comm])
  · exact horizontal_nonzero_of_balance h

/-- Joint recursive exhaustion: an off-channel admitted variation would produce
an uncancelled horizontal/phase response at some later return. Their initial
cancellation alone is insufficient. The future detection premise must be
calculated from the intrinsic action before this establishes C7 for DRK. -/
theorem exhaustion_of_recursive_balance (P : ClosureProposal K E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (producedState P) s)
    {horizontal : E → H} {phase : E → ℝ} {joint : H × ℝ → K}
    (dH : E → E →L[ℝ] H) (dV : E → E →L[ℝ] ℝ)
    (dJoint : E → H × ℝ →L[ℝ] K)
    (hformula : ∀ x, D.admitted x → kernelReturn P x = joint (horizontal x, phase x))
    (hH : ∀ x, D.admitted x → HasFDerivAt horizontal (dH x) x)
    (hV : ∀ x, D.admitted x → HasFDerivAt phase (dV x) x)
    (hJoint : ∀ x, D.admitted x → HasFDerivAt joint (dJoint x) (horizontal x, phase x))
    (s : E) (V L : Submodule ℝ E) (hLV : L ≤ V)
    (hvariations : ∀ v ∈ V, AdmittedVariation P D s v)
    (hdetect : ∀ v ∈ V, v ∉ L → ∃ n,
      let x := orbit P n s
      let w := transport P n s v
      dJoint x (dH x w, 0) + dJoint x (0, dV x w) ≠ 0) : V = L := by
  apply le_antisymm _ hLV
  intro v hv
  by_contra hnot
  obtain ⟨n, hn⟩ := hdetect v hv hnot
  exact hn (recursive_balance P D B hdiff dH dV dJoint hformula hH hV hJoint
    (hvariations v hv) n)

end Coupled
end Drk.DRK.RecursiveResponse
