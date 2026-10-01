import Drk.Papers.NoFreeParameters.C7Euler

/-! Exercise derived algebra dimension, genuine exponential returns, and the
joint branch theorem on a consistent analytic interface. These examples do
not assert intrinsic DRK generation or a geometric C7 counterexample. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology Drk.DRK Drk.FPL.ConjunctiveReturn

private theorem frequency_two :
    (2 * Complex.I) * (2 * Complex.I) = (-(2 ^ 2 : ℝ)) • (1 : ℂ) := by
  calc
    (2 * Complex.I) * (2 * Complex.I) = 4 * (Complex.I * Complex.I) := by ring
    _ = _ := by norm_num [Complex.I_mul_I, Complex.real_smul]

example : Module.finrank ℝ (Algebra.adjoin ℝ {2 * Complex.I}) = 2 :=
  generated_algebra_dimension _ (by norm_num : (0 : ℝ) < 2) frequency_two

example : NormedSpace.exp ((Real.pi / 2) • (2 * Complex.I)) + 1 = 0 :=
  euler_half_return _ (by norm_num : (0 : ℝ) < 2) frequency_two

example : NormedSpace.exp (Real.pi • (2 * Complex.I)) = 1 := by
  simpa using (positive_full_return _ (by norm_num : (0 : ℝ) < 2) frequency_two).2

-- A real scalar cannot satisfy the negative quadratic relation derived above.
example (q w : ℝ) (hw : 0 < w) : q * q ≠ -(w ^ 2) := by
  nlinarith [sq_nonneg q]

private instance : RKHS ℂ ℂ Unit ℂ where
  coeCLM := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ ℂ)
  coeCLM_injective := by
    intro z w h
    change (fun _ : Unit => z) = (fun _ : Unit => w) at h
    exact congrFun h ()

private def Q : ℂ →L[ℂ] ℂ := Complex.I • 1
private def U (t : ℝ) : ℂ →L[ℂ] ℂ := Complex.exp ((t : ℂ) * Complex.I) • 1

private theorem flow_returns (t : ℝ) : KernelTransport.ReturnsKernel (U t) := by
  intro z w
  have hn : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hc : star (Complex.exp ((t : ℂ) * Complex.I)) *
      Complex.exp ((t : ℂ) * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
    norm_num
  change inner ℂ (Complex.exp ((t : ℂ) * Complex.I) • RKHS.kerFun ℂ z 1)
    (Complex.exp ((t : ℂ) * Complex.I) • RKHS.kerFun ℂ w 1) = _
  rw [PhaseResponse.common_phase_preserves_pairing _ hc,
    RKHS.kerFun_inner, RKHS.kerFun_apply]
  simp

private theorem mixed_returns : KernelTransport.ReturnsKernel (ReturnInvariant.twoTerm Q 0 1) := by
  intro z w
  simp only [ReturnInvariant.twoTerm, Complex.ofReal_zero, zero_smul, Complex.ofReal_one,
    one_smul, zero_add, Q, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  rw [PhaseResponse.common_phase_preserves_pairing Complex.I (by simp),
    RKHS.kerFun_inner, RKHS.kerFun_apply]
  simp

private def P : ClosureProposal ℝ ℝ where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ _ => True
  action := fun s => some (1, s)

private def D : P.AdmittedDomain where
  admitted := fun _ => True
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun _ => trivial
  prior := fun {s} _ => ⟨s, trivial, rfl⟩

private theorem B : D.ReproductiveBranch :=
  ⟨⟨0, trivial⟩, fun {s} _ => ⟨s, trivial, rfl, trivial⟩⟩

private def presentations : Analytic.Presentations ℝ (ℝ × ℝ) ℕ where
  presentation := fun _ => Unit
  nonempty := fun _ => inferInstance
  value := fun s _ _ => (1, s)

private theorem analytic : Analytic.Realizes presentations atTop P := by
  intro s output
  constructor
  · intro h
    have he : (1, s) = output := Option.some.inj h
    subst output
    intro _
    exact tendsto_const_nhds
  · intro h
    have he : (1, s) = output := tendsto_nhds_unique tendsto_const_nhds (h ())
    change some (1, s) = some output
    rw [he]

private def dH : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
private def dV : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
private def dJoint : ℂ × ℝ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) - ContinuousLinearMap.snd ℝ ℂ ℝ

private theorem transport_identity (n : ℕ) :
    RecursiveResponse.transport P n 0 (1 : ℝ) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change WholeStateResponse.response P _ (RecursiveResponse.transport P n 0 1) = 1
    rw [ih]
    have hf : P.successor = id := by funext x; rfl
    rw [WholeStateResponse.response, hf]
    simp

-- All recursive returns use the same action, presentation, norm, phase balance,
-- generator and kernel. The algebra dimension is a conclusion at every step.
private theorem joint_test : ∀ _n : ℕ, ScalarConclusions Q (1 : ℂ) 0 1 := by
  have h := joint_recursive_consequences P D B presentations atTop analytic
    ({ evaluate := fun k z w => (k : ℂ) * RKHS.kernel ℂ z w 1,
       maintained := by intro z w; simp [P] } : KernelRealization P ℂ Unit)
    (fun _ _ => (show DifferentiableAt ℝ (fun x : ℝ => x) _ from differentiableAt_id))
    (fun _ _ => Eventually.of_forall (fun _ => rfl))
    (fun x => dH x) (fun x => dV x) (fun y => 1 + dJoint y)
    (fun _ => dH) (fun _ => dV) (fun _ => dJoint)
    (by intro x _; simp [ReturnBalance.kernelReturn, WholeStateResponse.realizedPair, P, dH, dV, dJoint])
    (fun _ _ => dH.hasFDerivAt) (fun _ _ => dV.hasFDerivAt)
    (fun x _ => by
      simpa only [zero_add] using
        (hasFDerivAt_const (1 : ℝ) (dH x, dV x)).add dJoint.hasFDerivAt)
    (fun _ => U) (fun _ => Q) (fun _ => 1)
    (by intro x _; simp [U])
    (by intro x _ v; simpa [U, Q, PhaseResponse.orbit] using PhaseResponse.orbit_hasDerivAt_zero v)
    (fun _ _ => Eventually.of_forall flow_returns)
    (fun _ => 0) (fun _ => 1) (fun _ _ => one_ne_zero)
    (by intro x _ z w; simpa [ReturnBalance.kernelReturn, WholeStateResponse.realizedPair, P]
      using (mixed_returns z w).symm)
    (s := 0) (v := 1)
    (show RecursiveResponse.AdmittedVariation P D 0 1 from
      ⟨id, rfl, hasDerivAt_id 0, Eventually.of_forall (fun _ => trivial)⟩)
    (by intro n; rw [transport_identity]; simp [dH, Q])
    (by intro n; rw [transport_identity]; norm_num [dJoint, dV])
  intro n
  exact (h n).2.2.2.2.2

-- The same recursively established conjunction gives zero kernel defect.
example (n : ℕ) : ReturnInvariant.kernelDefect (ReturnInvariant.twoTerm Q 0 1) () () = 0 :=
  no_kernel_defect_of_scalar_conclusions (joint_test n) () ()

-- Build on the SAME established joint return: compute its generated
-- absorber, verify C7 in this model, then obtain the downstream selection.
private theorem joint_generated_exhaustion (z : ℂ) :
    ∃ q ∈ Algebra.adjoin ℝ {Q}, q • (1 : ℂ) = z := by
  refine ⟨z.re • (1 : ℂ →L[ℂ] ℂ) + z.im • Q, ?_, ?_⟩
  · exact Subalgebra.add_mem _
      (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _)
  · simp [ContinuousLinearMap.smul_def, Q, Complex.real_smul]

-- Feed the output of the existing joint recursive proof into the C7 proof.
-- The same Q, u, coefficients, proposal and history are reused throughout.
private def jointBoundary : Submodule ℂ ℂ := ⊤
private theorem jointBoundaryStable : ∀ v ∈ jointBoundary, Q v ∈ jointBoundary :=
  fun _ _ => Submodule.mem_top
private theorem jointSeedMem : (1 : ℂ) ∈ jointBoundary := Submodule.mem_top

example (n : ℝ → ℕ)
    (hcount : ∀ k, letI := Drk.FPL.C7Euler.returnComplexAction (joint_test k)
      Module.finrank ℂ (Drk.FPL.C7Euler.boundaryOfReturn (joint_test k) jointBoundary
        jointBoundaryStable) = n (RecursiveResponse.orbit P k 0) - 1) :
    ∀ k, n (RecursiveResponse.orbit P k 0) = 2 := by
  apply Drk.FPL.C7Euler.recursive_boundary_dimension_two (X := Unit)
    P 0 (fun _ => Q) (fun _ => 1) (fun _ => 0) (fun _ => 1) joint_test
    (fun _ => jointBoundary) (fun _ => jointBoundaryStable) (fun _ => jointSeedMem) ?_ n hcount
  intro k
  dsimp only
  intro v _
  exact (Drk.FPL.C7Euler.mem_generated_absorber_iff Q
    (Drk.FPL.C7Euler.returnFrequency_pos (joint_test k))
    (Drk.FPL.C7Euler.returnFrequency_square (joint_test k)) 1
    (ReturnInvariant.twoTerm Q 0 1 v)).mpr
      (joint_generated_exhaustion (ReturnInvariant.twoTerm Q 0 1 v))

example (n : ℕ) : ScalarConclusions Q (1 : ℂ) 0 1 ∧
    (Drk.FPL.Exhaustion.complexLineModel).C7 := by
  have h := recursive_scalar_conclusions_with_c7 P 0 (fun _ => Q) (fun _ => 1)
    (fun _ => 0) (fun _ => 1) joint_test
    (fun _ => Drk.FPL.Exhaustion.complexLineModel)
    (fun _ _ _ => Submodule.mem_top) n
  exact ⟨h.1, h.2.2⟩

-- Identification is now a conclusion for a specified nonzero primitive
-- absorber. Supply the single-channel property of the evaluated image,
-- without passing containment, image equality or C7 to the recursive theorem.
example (n : ℕ) :
    (⊤ : Submodule ℂ ℂ).map (ReturnInvariant.twoTerm Q 0 1).toLinearMap = ⊤ ∧
      Drk.FPL.Exhaustion.complexLineModel.C7 := by
  have h := recursive_primitive_absorber_identification (X := Unit) P 0
    (fun _ => Q) (fun _ => 1) (fun _ => 0) (fun _ => 1) joint_test
    (fun _ => Drk.FPL.Exhaustion.complexLineModel)
    (fun _ _ _ => Submodule.mem_top)
    (fun _ => ⟨1, Submodule.mem_top, one_ne_zero⟩)
    (by
      intro k
      dsimp only
      intro x _ y _ hi
      have hcard := hi.fintype_card_le_finrank
      norm_num at hcard) n
  exact h.2

-- A changing produced history: 0 -> 1 -> 0, with the Gram transport U x
-- evaluated at each ACTUAL state x. The full state velocity changes sign.
-- This tests the recursive connection, not intrinsic DRK existence.
private def flipP : ClosureProposal ℝ ℝ where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ _ => True
  action := fun s => some (1, 1 - s)

private def flipD : flipP.AdmittedDomain where
  admitted := fun _ => True
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun _ => trivial
  prior := by
    intro s _
    refine ⟨1 - s, trivial, ?_⟩
    change flipP.action (1 - s) = some (flipP.kernel, s)
    simp [flipP]

private theorem flipB : flipD.ReproductiveBranch :=
  ⟨⟨0, trivial⟩, fun {s} _ => ⟨1 - s, trivial, rfl, trivial⟩⟩

private theorem flipDerivative (s : ℝ) :
    HasFDerivAt (flipP.successor) (-ContinuousLinearMap.id ℝ ℝ) s := by
  simpa only [zero_sub] using (hasFDerivAt_const (1 : ℝ) s).sub
    (hasFDerivAt_id (𝕜 := ℝ) s)

example : RecursiveResponse.orbit flipP 1 0 = 1 ∧
    RecursiveResponse.orbit flipP 2 0 = 0 := by
  norm_num [RecursiveResponse.orbit, Function.iterate_succ_apply',
    Drk.DRK.ClosureProposal.successor, flipP]

example : RecursiveResponse.transport flipP 1 0 1 = -1 := by
  change WholeStateResponse.response flipP 0 1 = -1
  rw [WholeStateResponse.response, (flipDerivative 0).fderiv]
  simp

-- No C7 proof is passed to the connector. The next admitted state and its
-- transported variation are obtained from the same pair-valued recursion.
example (n : ℕ) :
    (Drk.FPL.Exhaustion.complexLineModel).C7 ∧
      RecursiveResponse.AdmittedVariation flipP flipD
        (RecursiveResponse.orbit flipP (n + 1) 0)
        (RecursiveResponse.transport flipP (n + 1) 0 1) := by
  have h := recursive_c7_and_renewed_response flipP flipD flipB
    ({ evaluate := fun k z w => (k : ℂ) * RKHS.kernel ℂ z w 1,
       maintained := by intro z w; simp [flipP] } : KernelRealization flipP ℂ Unit)
    U
    (by
      intro x _ z w
      simpa [ReturnBalance.kernelReturn, WholeStateResponse.realizedPair,
        WholeStateResponse.gramReturn, flipP] using (flow_returns x z w).symm)
    (fun _ => Drk.FPL.Exhaustion.complexLineModel)
    (fun _ _ => inferInstance)
    (fun _ _ _ _ => Submodule.mem_top)
    (fun x _ => (flipDerivative x).differentiableAt)
    (s := 0) (v := 1)
    (show RecursiveResponse.AdmittedVariation flipP flipD 0 1 from
      ⟨id, rfl, hasDerivAt_id 0, Eventually.of_forall (fun _ => trivial)⟩) n
  exact ⟨h.2.2.2, h.2.2.1.2⟩

-- Connect the joint theorem's scalar output to the evaluated image, then to
-- the changing full-state history. No absorber, C7, channel-containment proof
-- or finite-dimensional instance is passed to this connector. The generator
-- is nonzero; its action is preserved throughout the recursive response.
example (n : ℕ) :
    ScalarConclusions Q (1 : ℂ) 0 1 ∧
      (⊤ : Submodule ℂ ℂ) =
        (⊤ : Submodule ℂ ℂ).map (ReturnInvariant.twoTerm Q 0 1).toLinearMap ∧
      RecursiveResponse.AdmittedVariation flipP flipD
        (RecursiveResponse.orbit flipP (n + 1) 0)
        (RecursiveResponse.transport flipP (n + 1) 0 1) := by
  have h := recursive_evaluated_c7_and_renewed_response (X := Unit) flipP flipD flipB
    (fun x _ => (flipDerivative x).differentiableAt)
    (s := 0) (v := 1)
    (show RecursiveResponse.AdmittedVariation flipP flipD 0 1 from
      ⟨id, rfl, hasDerivAt_id 0, Eventually.of_forall (fun _ => trivial)⟩)
    (fun _ => Q) (fun _ => 1) (fun _ => 0) (fun _ => 1) joint_test
    (fun _ => ⊤) (fun _ _ _ => Submodule.mem_top) n
  exact ⟨h.2.2.2.1, h.2.2.2.2, h.2.2.1.2⟩

#print axioms normalized_mul
#print axioms scalarMap_generator
#print axioms scalarMap_range
#print axioms generated_algebra_dimension
#print axioms exponential_formula
#print axioms euler_half_return
#print axioms positive_full_return
#print axioms scalar_consequences_of_joint_return
#print axioms no_kernel_defect_of_scalar_conclusions
#print axioms joint_recursive_consequences
#print axioms normalization_at_every_return
#print axioms kernel_defect_zero_at_recursive_return
#print axioms c7_at_every_recursive_return
#print axioms recursive_scalar_conclusions_with_c7
#print axioms recursive_evaluated_response_with_c7
#print axioms recursive_evaluated_c7_and_renewed_response
#print axioms recursive_primitive_absorber_identification
#print axioms recursive_c7_and_renewed_response
