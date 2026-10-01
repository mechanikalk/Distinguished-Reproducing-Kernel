import Drk.Papers.NoFreeParameters.JointResponse
import Drk.Papers.DistinguishedReproducingKernel.PhaseResponse

open Drk.DRK.PhaseResponse Drk.DRK.KernelTransport Drk.FPL.JointResponse
open scoped InnerProductSpace

noncomputable section

-- A real phase derivative can be nonzero while every Gram comparison is unchanged.
example : HasDerivAt (orbit (1 : ℂ)) Complex.I 0 := by
  simpa using orbit_hasDerivAt_zero (1 : ℂ)

example (v w : ℂ) : ⟪Complex.I * v, Complex.I * w⟫_ℂ = ⟪v, w⟫_ℂ := by
  exact common_phase_preserves_pairing Complex.I (by simp) v w

-- Exact Gram return allows phase transport; it does not itself fix a channel.
private def phaseTransport (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H →L[ℂ] H := Complex.I • ContinuousLinearMap.id ℂ H

private theorem phase_returns {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ] : ReturnsKernel (phaseTransport H) := by
  intro z w
  change ⟪Complex.I • RKHS.kerFun H z 1, Complex.I • RKHS.kerFun H w 1⟫_ℂ = _
  rw [common_phase_preserves_pairing Complex.I (by simp)]
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
  simp

example : phaseTransport ℂ 1 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  norm_num [phaseTransport] at him

-- Regression: the skew two-term route works on ANY invariant response, with
-- no finite-dimensional instance available and with nontrivial phase action.
example {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ] (A : Submodule ℂ H) :
    A = A.map (Drk.DRK.ReturnInvariant.twoTerm (phaseTransport H) 0 1).toLinearMap := by
  have hQ : (phaseTransport H).adjoint = -phaseTransport H := by
    change star (Complex.I • (1 : H →L[ℂ] H)) = -(Complex.I • (1 : H →L[ℂ] H))
    simp
  exact evaluated_response_c7 A (phaseTransport H) hQ 0 1
    (twoTerm_preserves A (phaseTransport H) (fun x hx => A.smul_mem Complex.I hx) 0 1)
    (by simpa [Drk.DRK.ReturnInvariant.twoTerm] using (phase_returns (X := X) (H := H)))

-- Constructing an evaluated image does not assert C7: the zero evaluation
-- preserves admission but has a proper image. Exact reproduction is needed.
example : ¬ (Drk.FPL.Exhaustion.ResponseData.evaluated (⊤ : Submodule ℂ ℂ)
    (0 : ℂ →ₗ[ℂ] ℂ) (fun _ _ => Submodule.zero_mem _)).C7 := by
  intro h
  change (⊤ : Submodule ℂ ℂ) = (⊤ : Submodule ℂ ℂ).map (0 : ℂ →ₗ[ℂ] ℂ) at h
  have hone : (1 : ℂ) ∈ (⊤ : Submodule ℂ ℂ).map (0 : ℂ →ₗ[ℂ] ℂ) := by
    rw [← h]
    exact Submodule.mem_top
  simp at hone

-- Finite-channel exhaustion permits this nontrivial phase rotation; no
-- pointwise-fixation premise is needed in the stronger theorem.
example : Drk.FPL.Exhaustion.complexLineModel.C7 := by
  apply exhaustion_of_finite_metric_channel _ (phaseTransport ℂ).toLinearMap
  · intro x _
    change ‖Complex.I • x‖ = ‖x‖
    simp
  · intro x _
    exact Submodule.mem_top

-- A genuine projection loses a nonzero direction and therefore cannot preserve
-- the maintained positive response metric. This is not a claimed DRK realization.
private abbrev Two := EuclideanSpace ℂ (Fin 2)

private def dropSecond : Two →ₗ[ℂ] Two where
  toFun v := PiLp.single 2 0 (v 0)
  map_add' v w := by simp [PiLp.single_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

private instance : RKHS ℂ Two (Fin 2) ℂ where
  coeCLM := ContinuousLinearMap.pi (fun i => PiLp.proj 2 _ i)
  coeCLM_injective := by
    intro x y h
    exact PiLp.ext (fun i => congrFun h i)

private def twoResponse : Drk.FPL.Exhaustion.ResponseData Two where
  admitted := ⊤
  absorber := Submodule.span ℂ {PiLp.single 2 0 1}
  absorber_le := le_top

private theorem twoResponse_line : Module.finrank ℂ twoResponse.absorber = 1 := by
  apply finrank_span_singleton
  simp

private theorem twoResponse_count : Module.finrank ℂ twoResponse.admitted = 3 - 1 := by
  change Module.finrank ℂ (⊤ : Submodule ℂ Two) = 3 - 1
  rw [finrank_top]
  simp [Two]

private theorem twoResponse_not_c7 : ¬ twoResponse.C7 :=
  twoResponse.higher_dimensions_excluded (n := 3) (by decide)
    twoResponse_line twoResponse_count

-- The mismatch witness concerns TWO ACTUAL evaluated responses. Their
-- independence contradicts one-channel evaluation. This premise cannot be
-- substituted for C6; this remains an interface regression,
-- not a full DRK counterexample.
example : ¬ Drk.FPL.Exhaustion.SingleChannel
    (twoResponse.admitted.map
      (Drk.DRK.ReturnInvariant.twoTerm (phaseTransport Two) 0 1).toLinearMap) := by
  let Q := phaseTransport Two
  have hQ : Q.adjoint = -Q := by
    change star (Complex.I • (1 : Two →L[ℂ] Two)) = -(Complex.I • (1 : Two →L[ℂ] Two))
    simp only [star_smul, star_one, Complex.star_def, Complex.conj_I]
    exact neg_smul Complex.I (1 : Two →L[ℂ] Two)
  have hK : ReturnsKernel (Drk.DRK.ReturnInvariant.twoTerm Q 0 1) := by
    simpa [Drk.DRK.ReturnInvariant.twoTerm, Q] using (phase_returns (X := Fin 2) (H := Two))
  have himage : twoResponse.admitted = twoResponse.admitted.map
      (Drk.DRK.ReturnInvariant.twoTerm Q 0 1).toLinearMap :=
    evaluated_response_c7 _ Q hQ 0 1 (fun _ _ => Submodule.mem_top) hK
  have hmismatch : twoResponse.admitted.map
      (Drk.DRK.ReturnInvariant.twoTerm Q 0 1).toLinearMap ≠ twoResponse.absorber := by
    intro hid
    exact twoResponse_not_c7 (himage.trans hid)
  obtain ⟨x, hx, y, hy, hi⟩ := absorber_mismatch_has_independent_evaluations
    twoResponse Q hQ 0 1 (fun _ _ => Submodule.mem_top) hK
    ⟨PiLp.single 2 0 1, Submodule.subset_span (Set.mem_singleton _), by simp⟩ hmismatch
  intro hsingle
  exact hsingle _ (Submodule.mem_map_of_mem hx) _ (Submodule.mem_map_of_mem hy) hi

-- Test the direct implication on an actual map into a proper nonzero channel.
-- This projection is a test case, not an imposed DRK closure prescription.
example : ∃ z w : Fin 2,
    Drk.DRK.ReturnInvariant.kernelDefect dropSecond.toContinuousLinearMap z w ≠ 0 := by
  apply higher_complex_dimension_kernel_defect twoResponse dropSecond.toContinuousLinearMap
    (n := 3)
  · intro x _
    apply Submodule.mem_span_singleton.mpr
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i <;> simp [dropSecond]
  · decide
  · exact twoResponse_line
  · exact twoResponse_count

-- The canonical scalar phase map is not a map into the proper absorber.
-- Its zero Gram defect does not make it a full DRK candidate. This test shows
-- precisely why the channel premise cannot be silently omitted or supplied
-- merely by exhibiting a kernel-preserving phase transport.
example : ¬ twoResponse.C7 ∧
    (∀ z w : Fin 2, Drk.DRK.ReturnInvariant.kernelDefect (phaseTransport Two) z w = 0) ∧
    ¬ (∀ x ∈ twoResponse.admitted, phaseTransport Two x ∈ twoResponse.absorber) := by
  refine ⟨twoResponse_not_c7, ?_, ?_⟩
  · exact (Drk.DRK.ReturnInvariant.returns_iff_defect_zero _).mp phase_returns
  · change ¬ (∀ x ∈ twoResponse.admitted, Complex.I • x ∈ twoResponse.absorber)
    intro h
    exact twoResponse_not_c7
      ((twoResponse.scalar_containment_iff_c7 Complex.I_ne_zero).mp h)

example : ¬ ∀ x ∈ (⊤ : Submodule ℂ Two), ‖dropSecond x‖ = ‖x‖ := by
  intro hmetric
  have hnonzero : (PiLp.single 2 1 (1 : ℂ) : Two) ≠ 0 := by simp
  have hsurvives := norm_preserving_response_nonzero ⊤ dropSecond hmetric
    Submodule.mem_top hnonzero
  apply hsurvives
  simp [dropSecond]

-- Positive response in one dimension and two dimensions: the contact balance
-- calculation alone does not assert exhaustion or select a dimension.
example : 0 < Drk.FPL.BoundaryTest.omega (1 : ℂ) (Complex.I • (1 : ℂ)) :=
  horizontal_phase_response_positive one_ne_zero

example : 0 < Drk.FPL.BoundaryTest.omega (PiLp.single 2 0 (1 : ℂ) : Two)
    (Complex.I • (PiLp.single 2 0 (1 : ℂ) : Two)) :=
  horizontal_phase_response_positive (by simp)

#print axioms tangent_ne_zero
#print axioms phaseLine_rank_one
#print axioms orbit_hasDerivAt_zero
#print axioms phaseLine_equivariant
#print axioms common_phase_preserves_pairing
#print axioms exists_nonzero_section
#print axioms kernel_supplies_phase
#print axioms generated_kernel_supplies_phase
#print axioms adjoint_comp_eq_id
#print axioms inner_preserved
#print axioms norm_preserved
#print axioms Requirements.necessity_iff_each
#print axioms Requirements.from_datum
#print axioms Requirements.failure_excludes_datum
#print axioms norm_preserving_response_injective
#print axioms norm_preserving_response_nonzero
#print axioms exhaustion_of_faithful_channel
#print axioms exhaustion_of_metric_preserving_channel
#print axioms exhaustion_of_finite_metric_channel
#print axioms dimension_two_of_metric_preserving_channel
#print axioms horizontal_phase_response_positive
#print axioms phase_balance_requires_horizontal
#print axioms exhaustion_of_kernel_return
#print axioms kernel_defect_of_not_c7
#print axioms exhaustion_of_twoTerm_kernel_return
#print axioms twoTerm_return_identity
#print axioms kernel_defect_of_not_c7_twoTerm
#print axioms twoTerm_preserves
#print axioms evaluated_response_c7
#print axioms absorber_mismatch_has_independent_evaluations
#print axioms identify_evaluated_absorber
#print axioms single_channel_evaluation_iff_c7
#print axioms Drk.FPL.Exhaustion.ResponseData.evaluated_mem
#print axioms higher_complex_dimension_kernel_defect
#print axioms Drk.FPL.ScalarResponse.exhaustion_of_metric_preserving_correction
