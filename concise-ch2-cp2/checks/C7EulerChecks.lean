import Drk.Papers.NoFreeParameters.C7Euler

/-! Start from a REAL plane and a real rotation operator. Construct the
complex action through the return, verify generated exhaustion, and apply
the dimension theorem. No complex action on Plane is assumed initially. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.C7Euler Drk.FPL.ConjunctiveReturn

private abbrev Plane := ℝ × ℝ

private instance : IsScalarTower ℝ (Plane →L[ℝ] Plane) Plane where
  smul_assoc _ _ _ := rfl

private def J : Plane →L[ℝ] Plane :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem square_J : J * J = (-(1 ^ 2 : ℝ)) • (1 : Plane →L[ℝ] Plane) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext <;> simp [J]

private theorem generated_exhaustion (v : Plane) :
    ∃ q ∈ Algebra.adjoin ℝ {J}, q • ((1, 0) : Plane) = v := by
  refine ⟨v.1 • (1 : Plane →L[ℝ] Plane) + v.2 • J, ?_, ?_⟩
  · exact Subalgebra.add_mem _
      (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _)
  · ext <;> simp [ContinuousLinearMap.smul_def, J]

private theorem plane_c7 :
    letI := complexAction (E := Plane) J (by norm_num : (0 : ℝ) < 1) square_J
    (generatedResponse J (by norm_num : (0 : ℝ) < 1) square_J ((1, 0) : Plane)).C7 :=
  (c7_iff_generated_exhaustion J (by norm_num) square_J ((1, 0) : Plane)).mpr
    generated_exhaustion

example : Nonempty (Algebra.adjoin ℝ {J} ≃ₐ[ℝ] ℂ) :=
  ⟨generatedComplexEquiv J (by norm_num) square_J⟩

example : NormedSpace.exp (Real.pi • J) + 1 = 0 := by
  simpa using euler_half_return J (by norm_num : (0 : ℝ) < 1) square_J

example :
    letI := complexAction (E := Plane) J (by norm_num : (0 : ℝ) < 1) square_J
    Module.finrank ℂ Plane = 1 :=
  complex_dimension_of_c7 J (by norm_num) square_J ((1, 0) : Plane)
    (by simp) plane_c7

-- The same derived scalar action preserves the original real scalar action.
example (r : ℝ) (v : Plane) :
    letI := complexAction (E := Plane) J (by norm_num : (0 : ℝ) < 1) square_J
    (r : ℂ) • v = r • v :=
  complexAction_extends_real J (by norm_num) square_J r v

example (n : ℕ)
    (hcount : letI := complexAction (E := Plane) J (by norm_num : (0 : ℝ) < 1) square_J
      Module.finrank ℂ Plane = n - 1) : n = 2 := by
  have hresponse : J • ((1, 0) : Plane) ≠ 0 := by
    simp [ContinuousLinearMap.smul_def, J]
  exact (c7_euler_selection J (by norm_num) square_J ((1, 0) : Plane)
    hresponse plane_c7 hcount).2.2.2.2

-- The RKHS can be larger than the selected boundary. This regression keeps
-- a second complex coordinate outside the boundary throughout the proof.
private abbrev Two := EuclideanSpace ℂ (Fin 2)
private instance : NormedSpace ℝ Two := NormedSpace.restrictScalars ℝ ℂ Two
private instance : IsScalarTower ℝ ℂ Two where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v
private instance : Module ℝ (Two →L[ℂ] Two) := inferInstance
private def phaseQ : Two →L[ℂ] Two := Complex.I • 1
private def seed : Two := PiLp.single 2 0 1
private def boundary : Submodule ℂ Two := Submodule.span ℂ {seed}

private instance : RKHS ℂ Two (Fin 2) ℂ where
  coeCLM := ContinuousLinearMap.pi (fun i => PiLp.proj 2 _ i)
  coeCLM_injective := by
    intro x y h
    exact PiLp.ext (fun i => congrFun h i)

private theorem phase_square :
    phaseQ * phaseQ = (-(1 ^ 2 : ℝ)) • (1 : Two →L[ℂ] Two) := by
  apply ContinuousLinearMap.ext
  intro v
  change Complex.I • (Complex.I • v) = (-(1 ^ 2 : ℝ)) • v
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  norm_num

private theorem phase_scalar : ScalarConclusions phaseQ seed 0 1 := by
  refine ⟨?_, ?_, 1, by norm_num, ?_, by norm_num, ?_, ?_, ?_⟩
  · change star (Complex.I • (1 : Two →L[ℂ] Two)) = -(Complex.I • 1)
    simp only [star_smul, star_one, Complex.star_def, Complex.conj_I]
    exact neg_smul Complex.I (1 : Two →L[ℂ] Two)
  · simp [phaseQ, seed]
  · apply ContinuousLinearMap.ext
    intro v
    change Complex.I • (Complex.I • v) = ((-(1 ^ 2 : ℝ)) : ℂ) • v
    rw [smul_smul, Complex.I_mul_I]
    norm_num
  · exact generated_algebra_dimension phaseQ (by norm_num) phase_square
  · exact euler_half_return phaseQ (by norm_num) phase_square
  · exact positive_full_return phaseQ (by norm_num) phase_square

private theorem boundary_stable : ∀ v ∈ boundary, phaseQ v ∈ boundary := by
  intro v hv
  exact boundary.smul_mem Complex.I hv

private theorem seed_mem : seed ∈ boundary := Submodule.subset_span (Set.mem_singleton _)

private theorem phase_generated (c : ℂ) :
    ∃ q ∈ Algebra.adjoin ℝ {phaseQ}, q • seed = c • seed := by
  refine ⟨c.re • (1 : Two →L[ℂ] Two) + c.im • phaseQ, ?_, ?_⟩
  · exact Subalgebra.add_mem _
      (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _)
  · change (c.re : ℂ) • seed + (c.im : ℂ) • (Complex.I • seed) = c • seed
    rw [smul_smul, ← add_smul, Complex.re_add_im]

private theorem boundary_containment :
    letI := returnComplexAction phase_scalar
    ∀ v ∈ boundary, Drk.DRK.ReturnInvariant.twoTerm phaseQ 0 1 v ∈
      (boundaryResponseOfReturn phase_scalar boundary boundary_stable seed_mem).absorber := by
  intro v hv
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
  have heq : Drk.DRK.ReturnInvariant.twoTerm phaseQ 0 1 v = (Complex.I * c) • seed := by
    rw [← hc]
    simp [Drk.DRK.ReturnInvariant.twoTerm, phaseQ, smul_smul, mul_comm]
  apply (mem_generated_absorber_iff phaseQ (returnFrequency_pos phase_scalar)
    (returnFrequency_square phase_scalar) seed _).mpr
  obtain ⟨q, hq, hqu⟩ := phase_generated (Complex.I * c)
  exact ⟨q, hq, hqu.trans heq.symm⟩

example : boundary ≠ ⊤ := by
  intro h
  have hr : Module.finrank ℂ boundary = 1 := finrank_span_singleton (by simp [seed])
  rw [h, finrank_top] at hr
  norm_num [Two] at hr

example (n : ℕ)
    (hcount : letI := returnComplexAction phase_scalar
      Module.finrank ℂ (boundaryOfReturn phase_scalar boundary boundary_stable) = n - 1) :
    n = 2 :=
  boundary_dimension_two_of_return_containment (X := Fin 2) phase_scalar boundary
    boundary_stable seed_mem boundary_containment hcount

#print axioms generatedComplexEquiv
#print axioms complexAction_extends_real
#print axioms mem_generated_absorber_iff
#print axioms c7_iff_generated_exhaustion
#print axioms complex_dimension_of_c7
#print axioms dimension_two_of_c7
#print axioms c7_euler_selection
#print axioms returnFrequency_pos
#print axioms returnFrequency_square
#print axioms boundary_selection_of_return_c7
#print axioms boundary_c7_of_return_containment
#print axioms boundary_dimension_two_of_return_containment
#print axioms recursive_boundary_dimension_two
