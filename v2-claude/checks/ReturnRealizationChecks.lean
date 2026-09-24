import Drk.Papers.NoFreeParameters

/-!
Exercise `ReturnRealization` on the one-dimensional model `H = ℂ`, `Q = i`,
and the conditional selection theorem on it. These are tests of the theorem
interfaces; the identity proposal below is not an intrinsic DRK realization.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Filter Topology Drk.DRK Drk.FPL
open scoped Drk.RealScalars

private instance : RKHS ℂ ℂ Unit ℂ where
  coeCLM := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ ℂ)
  coeCLM_injective := by
    intro z w h
    change (fun _ : Unit => z) = (fun _ : Unit => w) at h
    exact congrFun h ()

private def Q : ℂ →L[ℂ] ℂ := Complex.I • 1
private def U (t : ℝ) : ℂ →L[ℂ] ℂ := Complex.exp ((t : ℂ) * Complex.I) • 1

private theorem Q_skew : Q.adjoint = -Q := by
  change star (Complex.I • (1 : ℂ →L[ℂ] ℂ)) = -(Complex.I • 1)
  simp only [star_smul, star_one, Complex.star_def, Complex.conj_I]
  exact neg_smul Complex.I (1 : ℂ →L[ℂ] ℂ)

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

-- Skewness is DERIVED from the kernel-preserving flow; the response is nonzero.
private def R : ReturnRealization Unit ℂ :=
  ReturnRealization.ofFlow U Q (by simp [U])
    (by intro v; simpa [U, Q, PhaseResponse.orbit] using PhaseResponse.orbit_hasDerivAt_zero v)
    (Eventually.of_forall flow_returns) 0 1 one_ne_zero mixed_returns 1 (by simp [Q])

-- The frequency is computed, not chosen.
example : R.ω = 1 := by
  change Real.sqrt ((1 - (0 : ℝ) ^ 2) / (1 : ℝ) ^ 2) = 1
  norm_num

example : R.a ^ 2 + R.ω ^ 2 * R.b ^ 2 = 1 := R.ellipse
example : Module.finrank ℝ (Algebra.adjoin ℝ {R.Q}) = 2 := R.algebra_finrank
example : NormedSpace.exp ((Real.pi / R.ω) • R.Q) + 1 = 0 := R.euler_half_return
example (z w : Unit) : ReturnInvariant.kernelDefect R.T z w = 0 := R.defect_zero z w

-- The same realization at every produced state of an actual history.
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

private def orbitR (n : ℕ) : ReturnRealization Unit ℂ :=
  ReturnRealization.alongOrbit P D B (fun k z w => (k : ℂ) * RKHS.kernel ℂ z w 1)
    (by intro z w; simp [P])
    (fun _ => Q) (fun _ _ => Q_skew) (fun _ => 0) (fun _ => 1) (fun _ _ => one_ne_zero)
    (by
      intro x _ z w
      simpa [ReturnBalance.kernelReturn, WholeStateResponse.realizedPair,
        WholeStateResponse.gramReturn, P] using (mixed_returns z w).symm)
    (fun _ => 1) (fun _ _ => by simp [Q]) (s := 0) trivial n

example (n : ℕ) : (orbitR n).Q = Q := rfl
example (n : ℕ) : NormedSpace.exp ((Real.pi / (orbitR n).ω) • Q) + 1 = 0 :=
  (orbitR n).euler_half_return

-- Conditional selection on this model: the boundary response is the whole
-- one-dimensional space, which IS the line through the seed, and the count
-- hypothesis is supplied with n = 2.
private theorem top_eq_line : (⊤ : Submodule ℂ ℂ) = R.line := by
  symm
  apply eq_top_iff.mpr
  intro z _
  exact Submodule.mem_span_singleton.mpr ⟨z, mul_one z⟩

private theorem top_count : Module.finrank ℂ (⊤ : Submodule ℂ ℂ) = 2 - 1 := by
  rw [finrank_top]
  simp

example : (2 : ℕ) = 2 := R.fpl_conditional ⊤ top_eq_line top_count

-- The Fixed Point Law with the open obligations instantiated trivially and
-- the phase generator set taken to be {Q}. This shows the shape of the
-- theorem, not a discharge of any obligation.
private def trivialObligations : OpenObligations.Obligations ℝ ℝ where
  IntrinsicGeneration := fun _ => True
  CH2Realizes := True


example : (∃ G : Set (ℂ →L[ℂ] ℂ), Module.finrank ℝ (Algebra.adjoin ℝ G) = 2) ∧ (2 : ℕ) = 2 :=
  OpenObligations.fixed_point_law (X := Unit) (H := ℂ) trivialObligations P 2 trivial
    (fun _ => ⟨R, {R.Q}, ⊤, Set.mem_singleton _, OpenObligations.canonical_singleton R,
      top_eq_line, top_count⟩)

#print axioms Drk.FPL.EulerAlgebra.normalized_mul
#print axioms Drk.FPL.EulerAlgebra.scalarMap_generator
#print axioms Drk.FPL.EulerAlgebra.scalarMap_range
#print axioms Drk.FPL.EulerAlgebra.generated_algebra_dimension
#print axioms Drk.FPL.EulerAlgebra.exponential_formula
#print axioms Drk.FPL.EulerAlgebra.euler_half_return
#print axioms Drk.FPL.EulerAlgebra.positive_full_return
#print axioms ReturnRealization.gram
#print axioms ReturnRealization.defect_zero
#print axioms ReturnRealization.inverse_identity
#print axioms ReturnRealization.u_ne_zero
#print axioms ReturnRealization.nontrivial
#print axioms ReturnRealization.sq_lt_one
#print axioms ReturnRealization.ω_pos
#print axioms ReturnRealization.ω_sq
#print axioms ReturnRealization.quad
#print axioms ReturnRealization.quad_real
#print axioms ReturnRealization.ellipse
#print axioms ReturnRealization.algebra_finrank
#print axioms ReturnRealization.normalized_square
#print axioms ReturnRealization.exp_formula
#print axioms ReturnRealization.euler_half_return
#print axioms ReturnRealization.positive_full_return
#print axioms ReturnRealization.response_ne_of_balance
#print axioms ReturnRealization.returns_along_orbit
#print axioms ReturnRealization.response_ne_of_recursive_balance
#print axioms ReturnRealization.line_finrank
#print axioms ReturnRealization.fpl_conditional
#print axioms ReturnRealization.dimension_one_excluded
#print axioms ReturnRealization.higher_dimensions_excluded
#print axioms ReturnRealization.conclusions
#print axioms ReturnRealization.c7_of_return_containment
#print axioms Selection.norm_preserving_response_injective
#print axioms Selection.exhaustion_of_finite_metric_channel
-- The author's form of C5/C6 is a consequence, not an input.
example : ∃ ω : ℝ, 0 < ω ∧ R.Q * R.Q = (-(ω ^ 2 : ℝ) : ℂ) • 1 ∧
    R.a ^ 2 + ω ^ 2 * R.b ^ 2 = 1 := OpenObligations.phase_invariant R

#print axioms OpenObligations.phase_invariant
#print axioms OpenObligations.canonical_singleton
#print axioms OpenObligations.phase_algebra_finrank
#print axioms OpenObligations.canonical_of_boundaryGenerated
#print axioms OpenObligations.fixed_point_law
#print axioms OpenObligations.fixed_point_law_twoTerm
