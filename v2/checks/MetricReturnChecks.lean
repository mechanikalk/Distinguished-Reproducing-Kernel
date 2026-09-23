import Drk.Papers.NoFreeParameters.MetricReturn
import Mathlib.Algebra.Algebra.Prod

/-!
Checks of the stronger joint implication. These are algebra/response/interface
models, not proposed intrinsically generated DRK solutions. In particular the
identity action below is used only to test the theorem's explicit hypotheses.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology Drk.DRK
open Drk.FPL.MetricReturn

private def Q : ℂ := 2 * Complex.I

private theorem generates : Algebra.adjoin ℝ {Q} = ⊤ := by
  apply top_unique
  rw [← Complex.adjoin_I]
  apply Algebra.adjoin_le
  intro z hz
  have hzI : z = Complex.I := Set.mem_singleton_iff.mp hz
  rw [hzI]
  have hQ : Q ∈ Algebra.adjoin ℝ {Q} := Algebra.subset_adjoin (by simp)
  have h := (Algebra.adjoin ℝ {Q}).smul_mem hQ (1 / 2 : ℝ)
  simpa [Q, Complex.real_smul] using h

private theorem scalar_metric (v : ℂ) : ∀ᶠ t : ℝ in 𝓝 0,
    ‖NormedSpace.exp (t • Q) • v‖ = ‖v‖ := by
  apply Eventually.of_forall
  intro t
  rw [norm_smul, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
  simp [Q, Complex.real_smul]

-- Derive the complex algebra without supplying a positive return time.
example : ∃ w : ℝ, 0 < w ∧ ∃ e : ℂ ≃ₐ[ℝ] ℂ, e Q = (w : ℂ) * Complex.I := by
  apply complex_classification_of_metric Q Complex.finrank_real_complex generates
    scalar_metric (1 : ℂ)
  simp [Q]

-- A real expanding scalar cannot satisfy even local metric preservation.
example : ¬ ∀ v : ℝ, ∀ᶠ t : ℝ in 𝓝 0,
    ‖NormedSpace.exp (t • (1 : ℝ)) • v‖ = ‖v‖ := by
  intro h
  have hz := generator_inner_zero (1 : ℝ) h (1 : ℝ)
  norm_num at hz

private def proposal : ClosureProposal ℝ ℂ where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ _ => True
  action := fun s => some (1, s)

private def admitted : proposal.AdmittedDomain where
  admitted := fun _ => True
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun _ => trivial
  prior := fun _ => ⟨_, trivial, rfl⟩

private theorem branch : admitted.ReproductiveBranch :=
  ⟨⟨0, trivial⟩, fun {s} _ => ⟨s, trivial, rfl, trivial⟩⟩

private theorem increments (v : ℂ) : ∀ᶠ t : ℝ in 𝓝 0,
    WholeStateResponse.producedState proposal (0 + t • v) -
      WholeStateResponse.producedState proposal 0 ∈
        (channel (A := ℂ) (1 : ℂ)).map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := by
  apply Eventually.of_forall
  intro t
  refine ⟨t • v, ⟨t • v, by simp [orbitMap]⟩, ?_⟩
  simp [WholeStateResponse.producedState, proposal]

-- Exercise the combined theorem. Cyclicity and periodicity are outputs here.
example : Conclusions Q (1 : ℂ) := by
  apply joint_consequences proposal (s := 0)
    (show DifferentiableAt ℝ (fun z : ℂ => z) 0 from differentiableAt_id)
    (Eventually.of_forall (fun _ => rfl))
    (LinearIsometry.id : ℂ →ₗᵢ[ℝ] ℂ) Q 1
    Complex.finrank_real_complex generates scalar_metric
    (by simp [Q]) increments

-- Exercise stationarity + real phase balance + metric + channel containment
-- jointly. The phase is real; the horizontal response is a distinct complex
-- example of the theorem's general real response type.
example :
    HasFDerivAt (ReturnBalance.kernelReturn proposal) (0 : ℂ →L[ℝ] ℝ) 0 ∧
    Q • (1 : ℂ) ≠ 0 ∧ Conclusions Q (1 : ℂ) := by
  let dH : ℂ →L[ℝ] ℂ := Q • ContinuousLinearMap.id ℝ ℂ
  let dV : ℂ →L[ℝ] ℝ := (2 : ℝ) • Complex.reCLM
  let dJoint : ℂ × ℝ →L[ℝ] ℝ :=
    Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) -
      ContinuousLinearMap.snd ℝ ℂ ℝ
  have hJoint : HasFDerivAt (fun y : ℂ × ℝ => 1 + dJoint y) dJoint (dH 0, dV 0) := by
    simpa only [zero_add] using (hasFDerivAt_const (1 : ℝ) (dH 0, dV 0)).add dJoint.hasFDerivAt
  have h := joint_consequences_of_branch proposal admitted branch (s := 0)
    (Eventually.of_forall (fun _ => trivial))
    (show DifferentiableAt ℝ (fun z : ℂ => z) 0 from differentiableAt_id)
    (Eventually.of_forall (fun _ => rfl))
    (LinearIsometry.id : ℂ →ₗᵢ[ℝ] ℂ) Q (1 : ℂ)
    Complex.finrank_real_complex generates scalar_metric increments
    (horizontal := fun z => dH z) (phase := fun z => dV z)
    (joint := fun y => 1 + dJoint y)
    (Eventually.of_forall (fun z => by
      change (1 : ℝ) = 1 + dJoint (dH z, dV z)
      simp [dJoint, dH, dV, Q, Complex.mul_im]))
    dH.hasFDerivAt dV.hasFDerivAt hJoint (1 : ℂ)
    (by simp [dH]) (by norm_num [dJoint, dV])
  exact ⟨h.1, h.2.2⟩

-- Horizontal exhaustion must not collapse the distinct real phase coordinate
-- of the WHOLE state. Test E=ℂ inside F=ℂ×ℝ with its explicit isometric embedding.
private def largerProposal : ClosureProposal ℝ (ℂ × ℝ) where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ _ => True
  action := fun s => some (1, s)

example : ∀ v : ℂ, ∃ a : ℂ, a • (1 : ℂ) = v := by
  apply cyclicity_of_actual_action largerProposal (s := 0)
    (show DifferentiableAt ℝ (fun z : ℂ × ℝ => z) 0 from differentiableAt_id)
    (Eventually.of_forall (fun _ => rfl)) (LinearIsometry.inl ℝ ℂ ℝ) (1 : ℂ)
  intro v
  apply Eventually.of_forall
  intro t
  refine ⟨t • v, ⟨t • v, by simp [orbitMap]⟩, ?_⟩
  simp [WholeStateResponse.producedState, largerProposal]

-- Metric preservation alone permits more directions; the channel-increment
-- premise must do real work. This is NOT a counterexample to full DRK.
example : ¬ ∀ v : ℂ × ℂ, ∃ a : ℂ, a • ((1, 0) : ℂ × ℂ) = v := by
  intro h
  obtain ⟨a, ha⟩ := h (0, 1)
  have hs := congrArg Prod.snd ha
  simp at hs

#print axioms inner_zero_of_preserved_norm
#print axioms scalar_flow_derivative
#print axioms generator_inner_zero
#print axioms coefficients_of_metric_response
#print axioms complex_classification_of_metric
#print axioms cyclicity_of_actual_action
#print axioms joint_consequences
#print axioms joint_consequences_of_branch
