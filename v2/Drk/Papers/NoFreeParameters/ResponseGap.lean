-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.RecursiveJoint
import Drk.Papers.DistinguishedReproducingKernel.SectionRecursion
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Test the CONJUNCTION used in the attempted C5–C7 derivation.

This explicit response/interface example has a Hilbert metric, a generated
two-dimensional real scalar algebra, a quadratic metric-preserving generator
and its Euler return, a real phase contribution balancing a nonzero horizontal
contribution, and prior/future reproduction of nonzero carried content. The
ACTUAL produced-state update is the Euler half-return, s ↦ -s. All state-chart
variations are admitted and transported by the derivative of that update. A
variation outside ℂ • u has NONZERO balanced contributions at every return.

Those analytic/interface conditions therefore do not prove WHOLE-CHART
cyclicity. The pair derivative is (0, -v): surviving content belongs to Σ′,
with no change in K. H is not identified with C7's intrinsic boundary response,
so failure of whole-chart cyclicity does not establish a C7 obstruction.
This is not a full DRK model: intrinsic generation and the interpretation of
proper carriage/phase are not established, nor is a geometric candidate such
as CH³ constructed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ResponseGap

open Filter Topology
open DRK DRK.WholeStateResponse DRK.ReturnBalance DRK.RecursiveResponse
open DRK.SectionRecursion MetricReturn QuadraticReturn

-- Review role: DIAGNOSTIC | ResponseGap.H
abbrev H := EuclideanSpace ℂ (Fin 2)

/-- A carried nonzero vector; its scalar orbit is the first complex coordinate. -/
-- Review role: DIAGNOSTIC | ResponseGap.u
def u : H := EuclideanSpace.single 0 (-Complex.I)

/-- A state variation with an additional second complex coordinate. -/
-- Review role: DIAGNOSTIC | ResponseGap.extra
def extra : H := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

-- Review role: DIAGNOSTIC | ResponseGap.readout
def readout : H →L[ℝ] ℝ :=
  Complex.reCLM.comp
    ((PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 => ℂ) 0).restrictScalars ℝ)

-- Review role: DIAGNOSTIC | ResponseGap.phase
def phase : H →L[ℝ] ℝ := readout

-- Review role: DIAGNOSTIC | ResponseGap.jointDerivative
def jointDerivative : H × ℝ →L[ℝ] ℝ :=
  readout.comp (ContinuousLinearMap.fst ℝ H ℝ) + ContinuousLinearMap.snd ℝ H ℝ

-- Review role: DIAGNOSTIC | ResponseGap.joint
def joint (x : H × ℝ) : ℝ := 1 + jointDerivative x

/-- A structural coefficient chart with nonzero additional carried content.
The designated kernel 1 is fixed and suppressed in the state chart. -/
-- Review role: DIAGNOSTIC | ResponseGap.proposal
def proposal : ClosureProposal ℝ H where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ s => s ≠ 0
  action := fun s => some (1, -s)

-- Review role: DIAGNOSTIC | ResponseGap.domain
def domain : proposal.AdmittedDomain where
  admitted := fun s => s ≠ 0
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun hs => hs
  prior := fun {s} hs =>
    ⟨-s, neg_ne_zero.mpr hs, by simp [ClosureProposal.ExactReturn, proposal]⟩

-- Review role: DIAGNOSTIC | ResponseGap.u_ne_zero
theorem u_ne_zero : u ≠ 0 := by
  simp [u]

-- Review role: DIAGNOSTIC | ResponseGap.branch
theorem branch : domain.ReproductiveBranch :=
  ⟨⟨u, u_ne_zero⟩, fun {s} hs => ⟨-s, hs, rfl, neg_ne_zero.mpr hs⟩⟩

-- Review role: DIAGNOSTIC | ResponseGap.actual_derivative
theorem actual_derivative (s : H) :
    HasFDerivAt (proposal.successor) (-ContinuousLinearMap.id ℝ H) s :=
  (hasFDerivAt_id s).neg

/-- Exact K return retains the full produced-state derivative in the second
component. No identification of that component with C7's response is made. -/
-- Review role: DIAGNOSTIC | ResponseGap.actual_pair_derivative
theorem actual_pair_derivative (s : H) :
    HasFDerivAt (realizedPair proposal)
      ((0 : H →L[ℝ] ℝ).prod (-ContinuousLinearMap.id ℝ H)) s := by
  have h := pair_response proposal (actual_derivative s).differentiableAt
    (Filter.Eventually.of_forall (fun x => ⟨-x, rfl⟩))
  simpa only [response, (actual_derivative s).fderiv] using h

/-- Every surviving direction is in Σ′; the kernel component is zero. -/
-- Review role: DIAGNOSTIC | ResponseGap.actual_pair_response
theorem actual_pair_response (s v : H) :
    fderiv ℝ (realizedPair proposal) s v = (0, -v) := by
  rw [(actual_pair_derivative s).fderiv]
  rfl

-- Review role: DIAGNOSTIC | ResponseGap.actual_metric
theorem actual_metric (x s : H) :
    ‖proposal.successor x - proposal.successor s‖ = ‖x - s‖ := by
  change ‖-x - -s‖ = ‖x - s‖
  rw [neg_sub_neg, norm_sub_rev]

/-- Every state-chart direction is the velocity of an actually admitted curve.
Nonzero carriage is preserved locally, not replaced by the predicate True. -/
-- Review role: DIAGNOSTIC | ResponseGap.all_variations
theorem all_variations (v : H) : AdmittedVariation proposal domain u v := by
  have hd : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  refine ⟨fun t : ℝ => u + t • v, by simp, hd, ?_⟩
  have hn : ∀ᶠ x : H in 𝓝 u, x ≠ 0 := isOpen_compl_singleton.mem_nhds u_ne_zero
  have ht : Tendsto (fun t : ℝ => u + t • v) (𝓝 0) (𝓝 u) := by
    simpa only [ContinuousAt, zero_smul, add_zero] using hd.continuousAt
  exact ht.eventually hn

-- Review role: DIAGNOSTIC | ResponseGap.return_formula
theorem return_formula (x : H) :
    kernelReturn proposal x = joint (proposal.successor x, phase x) := by
  change (1 : ℝ) = 1 + jointDerivative (-x, phase x)
  simp [jointDerivative, phase]

-- Review role: DIAGNOSTIC | ResponseGap.joint_hasFDerivAt
theorem joint_hasFDerivAt (x : H × ℝ) : HasFDerivAt joint jointDerivative x := by
  simpa only [zero_add] using (hasFDerivAt_const (1 : ℝ) x).add jointDerivative.hasFDerivAt

/-- Nonzero horizontal generator response and the opposite real phase response. -/
-- Review role: DIAGNOSTIC | ResponseGap.generator_contributions
theorem generator_contributions :
    jointDerivative (Complex.I • u, 0) = 1 ∧
    jointDerivative (0, phase (-(Complex.I • u))) = -1 := by
  norm_num [jointDerivative, readout, phase, u, Complex.mul_re, Complex.mul_im]

-- Review role: DIAGNOSTIC | ResponseGap.generator_response_ne_zero
theorem generator_response_ne_zero : Complex.I • u ≠ 0 :=
  smul_ne_zero Complex.I_ne_zero u_ne_zero

/-- The same quadratic scalar flow preserves the given Hilbert norm. -/
-- Review role: DIAGNOSTIC | ResponseGap.scalar_metric
theorem scalar_metric (v : H) (t : ℝ) :
    ‖NormedSpace.exp (t • Complex.I) • v‖ = ‖v‖ := by
  rw [norm_smul, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
  simp [Complex.real_smul]

/-- Quadratic relation, Euler half-return, and full scalar return all hold. -/
-- Review role: DIAGNOSTIC | ResponseGap.quadratic_euler_return
theorem quadratic_euler_return :
    Complex.I ^ 2 = -(1 : ℂ) ∧
    NormedSpace.exp (Real.pi • Complex.I) + 1 = 0 ∧
    NormedSpace.exp ((2 * Real.pi) • Complex.I) = 1 := by
  refine ⟨Complex.I_sq, ?_, ?_⟩
  · rw [← Complex.exp_eq_exp_ℂ]
    simp [Complex.real_smul]
  · rw [← Complex.exp_eq_exp_ℂ]
    simp [Complex.real_smul]

/-- The scalar algebra is generated and has real dimension two, while the
whole state chart has complex dimension two. Its intrinsic boundary response
has not been identified. -/
-- Review role: DIAGNOSTIC | ResponseGap.dimensions_and_generation
theorem dimensions_and_generation :
    Module.finrank ℝ ℂ = 2 ∧ Algebra.adjoin ℝ {Complex.I} = ⊤ ∧
    Module.finrank ℂ H = 2 := by
  exact ⟨Complex.finrank_real_complex, Complex.adjoin_I, by simp [H]⟩

/-- The Euler piece is identified with the actual update, not just an
unrelated scalar action satisfying a periodic identity. -/
-- Review role: DIAGNOSTIC | ResponseGap.actual_update_is_euler_half_return
theorem actual_update_is_euler_half_return (s : H) :
    proposal.successor s = NormedSpace.exp (Real.pi • Complex.I) • s := by
  change -s = NormedSpace.exp (Real.pi • Complex.I) • s
  rw [← Complex.exp_eq_exp_ℂ]
  simp [Complex.real_smul]

/-- The actual states alternate under the Euler half-return. -/
-- Review role: DIAGNOSTIC | ResponseGap.actual_history
theorem actual_history (s : H) (n : ℕ) : orbit proposal n s = (-1 : ℝ) ^ n • s := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit, Function.iterate_succ_apply']
    change -orbit proposal n s = (-1 : ℝ) ^ (n + 1) • s
    rw [ih, pow_succ']
    simp only [mul_smul, neg_one_smul]

/-- Differentiate the SAME changing-state history at every event. -/
-- Review role: DIAGNOSTIC | ResponseGap.transported_variation
theorem transported_variation (s v : H) (n : ℕ) :
    transport proposal n s v = (-1 : ℝ) ^ n • v := by
  induction n with
  | zero => simp [transport]
  | succ n ih =>
    change response proposal (orbit proposal n s) (transport proposal n s v) = _
    rw [response, (actual_derivative _).fderiv, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.id_apply, ih, pow_succ']
    simp only [mul_smul, neg_one_smul]

/-- The simultaneous coupled equation holds on the same recursively
transported variation, for every admitted state direction and every n. -/
-- Review role: DIAGNOSTIC | ResponseGap.recursive_joint_balance
theorem recursive_joint_balance (v : H) (n : ℕ) :
    jointDerivative (-transport proposal n u v, 0) +
      jointDerivative (0, phase (transport proposal n u v)) = 0 := by
  exact recursive_balance proposal domain branch
    (fun s _ => (actual_derivative s).differentiableAt)
    (fun _ => -ContinuousLinearMap.id ℝ H) (fun _ => phase) (fun _ => jointDerivative)
    (horizontal := proposal.successor) (phase := phase) (joint := joint)
    (fun x _ => return_formula x) (fun x _ => actual_derivative x)
    (fun _ _ => phase.hasFDerivAt)
    (fun x _ => joint_hasFDerivAt (proposal.successor x, phase x))
    (all_variations v) n

/-- The extra response cannot be generated from u by this scalar algebra. -/
-- Review role: DIAGNOSTIC | ResponseGap.extra_not_cyclic
theorem extra_not_cyclic : ¬ ∃ a : ℂ, a • u = extra := by
  rintro ⟨a, ha⟩
  have h := congrArg (fun v : H => v 1) ha
  simp [u, extra] at h

/-- Updating the generated channel with the state does not remove the extra
response: it remains outside the channel at every produced state. -/
-- Review role: DIAGNOSTIC | ResponseGap.extra_outside_each_channel
theorem extra_outside_each_channel (n : ℕ) :
    ¬ ∃ a : ℂ, a • orbit proposal n u = transport proposal n u extra := by
  rintro ⟨a, ha⟩
  rw [actual_history, transported_variation, smul_comm a ((-1 : ℝ) ^ n) u] at ha
  have h := congrArg (fun v : H => (((-1 : ℝ) ^ n)⁻¹) • v) ha
  have hr : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  apply extra_not_cyclic
  exact ⟨a, by simpa only [smul_smul, inv_mul_cancel₀ hr, one_smul] using h⟩

/-- This off-channel response has nonzero horizontal AND real phase
contributions which balance at EVERY reproduced event. -/
-- Review role: DIAGNOSTIC | ResponseGap.extra_balances_forever
theorem extra_balances_forever (n : ℕ) :
    jointDerivative (-transport proposal n u extra, 0) = -((-1 : ℝ) ^ n) ∧
    jointDerivative (0, phase (transport proposal n u extra)) = (-1 : ℝ) ^ n := by
  have hr : readout extra = 1 := by norm_num [readout, extra]
  rw [transported_variation]
  change readout (-((-1 : ℝ) ^ n • extra)) + 0 = -((-1 : ℝ) ^ n) ∧
    readout 0 + readout ((-1 : ℝ) ^ n • extra) = (-1 : ℝ) ^ n
  simp [hr]

/-- An admitted off-channel direction survives every return with both
contributions NONZERO. Vanishing response is not the reason it survives. -/
-- Review role: DIAGNOSTIC | ResponseGap.extra_survives_with_nonzero_balance
theorem extra_survives_with_nonzero_balance :
    AdmittedVariation proposal domain u extra ∧
    (¬ ∃ a : ℂ, a • u = extra) ∧
    ∀ n : ℕ, jointDerivative (-transport proposal n u extra, 0) ≠ 0 ∧
      jointDerivative (0, phase (transport proposal n u extra)) ≠ 0 ∧
      jointDerivative (-transport proposal n u extra, 0) +
        jointDerivative (0, phase (transport proposal n u extra)) = 0 := by
  refine ⟨all_variations extra, extra_not_cyclic, fun n => ?_⟩
  rw [(extra_balances_forever n).1, (extra_balances_forever n).2]
  have hn : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  exact ⟨neg_ne_zero.mpr hn, hn, neg_add_cancel _⟩

/-- The conclusion fails when its response space is instantiated with the
WHOLE state chart H. This is not a C7 failure without a justified identification
of H with the complete intrinsic horizontal boundary response. -/
-- Review role: DIAGNOSTIC | ResponseGap.not_joint_conclusions
theorem not_joint_conclusions : ¬ Conclusions Complex.I u := by
  intro h
  exact extra_not_cyclic (h.1 extra)

end Drk.FPL.ResponseGap
