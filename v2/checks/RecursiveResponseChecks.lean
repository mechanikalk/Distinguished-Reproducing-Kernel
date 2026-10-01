import Drk.Papers.DistinguishedReproducingKernel.RecursiveResponse
import Drk.Papers.NoFreeParameters.RecursiveJoint
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Recursive/interface checks, not intrinsically generated DRK solutions.
They distinguish a single successful first-order return from consistency
of the SAME variation under further production and renewed admission.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology Drk.DRK Drk.DRK.WholeStateResponse
open Drk.DRK.RecursiveResponse

-- A metric-preserving two-cycle. The exact return equation holds at both
-- admitted states, but its ambient derivative is zero only at the first.
private def flipProposal : ClosureProposal ℝ ℝ where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ _ => True
  action := fun x => some (1 + x ^ 3 - x ^ 2, 1 - x)

private def flipDomain : flipProposal.AdmittedDomain where
  admitted := fun x => x = 0 ∨ x = 1
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun _ => trivial
  prior := by
    intro s hs
    rcases hs with rfl | rfl
    · exact ⟨1, Or.inr rfl, by norm_num [ClosureProposal.ExactReturn, flipProposal]⟩
    · exact ⟨0, Or.inl rfl, by norm_num [ClosureProposal.ExactReturn, flipProposal]⟩

private theorem flipBranch : flipDomain.ReproductiveBranch := by
  refine ⟨⟨0, Or.inl rfl⟩, ?_⟩
  intro s hs
  rcases hs with rfl | rfl
  · exact ⟨1, Or.inl rfl, by norm_num [ClosureProposal.ExactReturn, flipProposal], Or.inr rfl⟩
  · exact ⟨0, Or.inr rfl, by norm_num [ClosureProposal.ExactReturn, flipProposal], Or.inl rfl⟩

private theorem flipDerivative (s : ℝ) :
    HasFDerivAt (flipProposal.successor) (-ContinuousLinearMap.id ℝ ℝ) s := by
  simpa only [zero_sub] using (hasFDerivAt_const (1 : ℝ) s).sub (hasFDerivAt_id (𝕜 := ℝ) s)

private theorem flipDiff (s : ℝ) (_ : flipDomain.admitted s) :
    DifferentiableAt ℝ (flipProposal.successor) s := (flipDerivative s).differentiableAt

private theorem flipMetric (s : ℝ) (_ : flipDomain.admitted s) :
    ∀ᶠ x in 𝓝 s, ‖flipProposal.successor x - flipProposal.successor s‖ = ‖x - s‖ := by
  apply Eventually.of_forall
  intro x
  change ‖(1 - x) - (1 - s)‖ = ‖x - s‖
  rw [show (1 - x) - (1 - s) = -(x - s) by ring, norm_neg]

private theorem flipResponse (s : ℝ) :
    response flipProposal s = -ContinuousLinearMap.id ℝ ℝ := (flipDerivative s).fderiv

private def returnFormula (x : ℝ) : ℝ := 1 + x ^ 3 - x ^ 2
private def returnDerivative (x : ℝ) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.toSpanSingleton ℝ (3 * x ^ 2 - 2 * x)

private theorem returnDerivative_correct (x : ℝ) :
    HasFDerivAt returnFormula (returnDerivative x) x := by
  have h := ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 3)).sub
    ((hasDerivAt_id x).pow 2)
  convert h.hasFDerivAt using 1; simp [returnDerivative, pow_two]

private theorem level (x : ℝ) (hx : flipDomain.admitted x) : returnFormula x = 1 := by
  rcases hx with rfl | rfl <;> norm_num [returnFormula]

-- Prior and further production use the very same admitted domain.
example : flipProposal.successor '' {s | flipDomain.admitted s} =
    {s | flipDomain.admitted s} := admitted_image_eq flipProposal flipDomain flipBranch

-- All recursive responses retain their norm; later failure below cannot be
-- avoided by discarding the offending tangent during an intermediate update.
example (n : ℕ) : ‖transport flipProposal n 0 1‖ = 1 := by
  simpa using transport_norm flipProposal flipDomain flipBranch flipDiff flipMetric
    (Or.inl rfl : flipDomain.admitted 0) n (1 : ℝ)

-- The first-order equation at the first state passes.
example : returnDerivative 0 (transport flipProposal 0 0 1) = 0 := by
  norm_num [returnDerivative, transport]

-- The SAME variation, fed into the next return, fails.
private theorem later_failure :
    returnDerivative (orbit flipProposal 1 0) (transport flipProposal 1 0 1) ≠ 0 := by
  simp only [transport, flipResponse]
  norm_num [orbit, returnDerivative, Drk.DRK.ClosureProposal.successor, flipProposal]

example : ¬ AdmittedVariation flipProposal flipDomain 0 1 :=
  future_failure_excludes_variation flipProposal flipDomain flipBranch flipDiff
    returnDerivative level (fun x _ => returnDerivative_correct x) ⟨1, later_failure⟩

-- The full recursive constraint space is smaller than the first kernel.
example : LinearMap.ker (returnDerivative 0).toLinearMap = ⊤ := by
  ext v
  simp [returnDerivative]

example : recursiveConstraintSpace flipProposal returnDerivative 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro v hv
  have hall : ∀ n, returnDerivative (orbit flipProposal n 0)
      (transport flipProposal n 0 v) = 0 := by
    simpa only [recursiveConstraintSpace, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply] using hv
  have h1 := hall 1
  simp only [transport, flipResponse] at h1
  have hz : v = 0 := by
    norm_num [orbit, returnDerivative, Drk.DRK.ClosureProposal.successor, flipProposal] at h1
    exact h1
  exact hz ▸ Submodule.zero_mem _

-- Apply the actual two-input balance theorem, rather than merely supplying
-- an arbitrary diagnostic: horizontal=x+x³, real phase=x+x², joint=1+h-p.
-- At the initial state both contributions are NONZERO and cancel.
example : ¬ AdmittedVariation flipProposal flipDomain 0 1 := by
  intro hv
  let dH (x : ℝ) : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (1 + 3 * x ^ 2)
  let dV (x : ℝ) : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (1 + 2 * x)
  let dJ : ℝ × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
  have hH (x : ℝ) : HasFDerivAt (fun y : ℝ => y + y ^ 3) (dH x) x := by
    convert ((hasDerivAt_id x).add ((hasDerivAt_id x).pow 3)).hasFDerivAt using 1; simp [dH]
  have hV (x : ℝ) : HasFDerivAt (fun y : ℝ => y + y ^ 2) (dV x) x := by
    convert ((hasDerivAt_id x).add ((hasDerivAt_id x).pow 2)).hasFDerivAt using 1; simp [dV]
  have hJ (x : ℝ) : HasFDerivAt (fun y : ℝ × ℝ => 1 + dJ y) dJ (x + x ^ 3, x + x ^ 2) := by
    simpa only [zero_add] using (hasFDerivAt_const (1 : ℝ) (x + x ^ 3, x + x ^ 2)).add
      dJ.hasFDerivAt
  have hb := recursive_balance flipProposal flipDomain flipBranch flipDiff dH dV (fun _ => dJ)
    (horizontal := fun x => x + x ^ 3) (phase := fun x => x + x ^ 2) (joint := fun y => 1 + dJ y)
    (fun x _ => by change 1 + x ^ 3 - x ^ 2 = 1 + ((x + x ^ 3) - (x + x ^ 2)); ring)
    (fun x _ => hH x) (fun x _ => hV x) (fun x _ => hJ x) hv 1
  simp only [transport, flipResponse] at hb
  norm_num [orbit, Drk.DRK.ClosureProposal.successor, flipProposal, dH, dV, dJ] at hb

-- A separate derivative check: when the whole state changes, the second
-- derivative factor is evaluated at that produced state, not at the input.
private def squareProposal : ClosureProposal ℝ ℝ where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ _ => True
  action := fun x => some (1, x ^ 2)

private theorem squareResponse (x : ℝ) : response squareProposal x =
    ContinuousLinearMap.toSpanSingleton ℝ (2 * x) := by
  have h : HasDerivAt (squareProposal.successor) (2 * x) x := by
    simpa using (hasDerivAt_id x).pow 2
  exact h.hasFDerivAt.fderiv

example : transport squareProposal 2 2 1 = 32 := by
  simp only [transport, squareResponse]
  norm_num [orbit, Drk.DRK.ClosureProposal.successor, squareProposal]

example : (response squareProposal 2).comp (response squareProposal 2) 1 = 16 := by
  norm_num [squareResponse]

-- Exercise the scalar/Euler integration using actual admitted curves, with
-- periodicity and cyclicity supplied as conclusions of the recursive route.
private def complexProposal : ClosureProposal ℝ ℂ where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ _ => True
  action := fun z => some (1, z)

private def complexDomain : complexProposal.AdmittedDomain where
  admitted := fun _ => True
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun _ => trivial
  prior := fun _ => ⟨_, trivial, rfl⟩

private theorem complexBranch : complexDomain.ReproductiveBranch :=
  ⟨⟨0, trivial⟩, fun {s} _ => ⟨s, trivial, rfl, trivial⟩⟩

example : Drk.FPL.MetricReturn.Conclusions Complex.I (1 : ℂ) := by
  apply Drk.FPL.RecursiveJoint.joint_consequences_of_recursion
    complexProposal complexDomain complexBranch
    (fun _ _ => show DifferentiableAt ℝ (fun z : ℂ => z) _ from differentiableAt_id)
    (g := fun _ => (1 : ℝ)) (fun _ => (0 : ℂ →L[ℝ] ℝ))
    (fun _ _ => rfl) (fun x _ => hasFDerivAt_const (1 : ℝ) x)
    (0 : ℂ) (LinearIsometry.id : ℂ →ₗᵢ[ℝ] ℂ) Complex.I (1 : ℂ)
    Complex.finrank_real_complex Complex.adjoin_I
  · intro v
    apply Eventually.of_forall
    intro t
    rw [norm_smul, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
    simp [Complex.real_smul]
  · simp
  · intro v
    refine ⟨fun t : ℝ => t • v, by simp, ?_, Eventually.of_forall (fun _ => trivial)⟩
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  · intro v hv
    exact (hv ⟨v, mul_one v⟩).elim

-- FOL 04.1 uses exactly D.admitted from the existing domain. Unpacking the
-- image theorem requires no separate admission set, state type or update.
example {Kernel State : Type*} [Zero Kernel] [Zero State]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) (state : State) :
    D.admitted state ↔
      ∃ prior : State, D.admitted prior ∧ P.successor prior = state := by
  change state ∈ {s | D.admitted s} ↔
    state ∈ P.successor '' {s | D.admitted s}
  rw [admitted_image_eq P D B]

#print axioms produced_transition
#print axioms admitted_image_eq
#print axioms orbit_admitted
#print axioms orbit_output
#print axioms orbit_chain
#print axioms hasFDerivAt_orbit
#print axioms transport_cocycle
#print axioms transport_norm
#print axioms transport_ne_zero
#print axioms AdmittedVariation.admitted
#print axioms AdmittedVariation.iterate
#print axioms constraint_of_admitted_variation
#print axioms recursive_constraint
#print axioms future_failure_excludes_variation
#print axioms variation_mem_recursiveConstraintSpace
#print axioms exhaustion_of_recursive_constraints
#print axioms recursive_balance
#print axioms balanced_contributions_nonzero_iff
#print axioms exhaustion_of_recursive_balance
#print axioms Drk.FPL.RecursiveJoint.cyclicity_of_recursive_constraints
#print axioms Drk.FPL.RecursiveJoint.joint_consequences_of_recursion
