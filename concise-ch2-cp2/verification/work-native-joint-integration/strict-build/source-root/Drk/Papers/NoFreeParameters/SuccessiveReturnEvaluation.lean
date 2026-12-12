import Drk.Papers.NoFreeParameters.GlobalReturnSuccessor

/-!
Two actual evaluations of the existing shared CH2 construction, on either
kernel branch. The shared action is not changed or alternated: its forward
coordinate returns are Q and Q. Its inverse pullbacks use Q† and Q†. The
calculated second successor is antipodal on the carried frame and content;
the kernel already returns exactly at each event. Four evaluations return
the entire state in this particular quarter-return construction.

These are calculations in GlobalReturnSuccessor, not a characterization
of every DRK realization or an identification of an unspecified two-step
action with an adjoint pair. No finite-return replacement of the core datum
is introduced. The admitted state's own frame supplies the quadratic.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.SuccessiveReturnEvaluation

open Matrix GlobalReturnSuccessor CarriedAnchorFrame CommutatorSelection
  KernelSectionTransport KernelJetCarrier

variable (compact : Bool) (Index : Type*) (δ : ℂ) (ν : Vec)

private theorem carried_first_direction {s : State compact Index}
    (hs : Admitted compact Index δ ν s) :
    (sharedReturn δ ν).mulVec s.direction = -companion s.phase s.direction := by
  have hunit : (∑ i, star (s.direction i) * s.direction i) = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hs.2.1.2
    simpa [Complex.normSq_eq_conj_mul_self, Complex.star_def] using h
  have ho₀ := companion_orthogonal s.phase s.direction
  simp only [Fin.sum_univ_two] at ho₀
  have ho := congrArg star ho₀
  simp only [star_add, StarMul.star_mul, star_star, star_zero] at ho
  have hz : (∑ i, star (companion s.phase s.direction i) * s.direction i) = 0 := by
    simpa only [Fin.sum_univ_two, mul_comm] using ho
  rw [← hs.2.2, stateGenerator, tangentGenerator_eq_pairBlock]
  ext i
  simp only [pairBlock, mulVec, dotProduct, Pi.neg_apply, sub_mul,
    Finset.sum_sub_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hz, hunit]
  simp

/-- The first actual successor retains the phase and regenerated operator,
while its carried direction advances to the negative companion. -/
-- Review role: BRIDGE | SuccessiveReturnEvaluation.actual_successor_frame
theorem actual_successor_frame {s : State compact Index}
    (hs : Admitted compact Index δ ν s) :
    let next := (proposal compact Index δ ν).successor s
    next.phase = s.phase ∧
      next.direction = -companion s.phase s.direction ∧
      stateGenerator next = sharedReturn δ ν := by
  exact ⟨rfl, carried_first_direction compact Index δ ν hs,
    generator_regenerated compact Index δ ν hs⟩

/-- Admission supplies the existing calculated quadratic for the actual
shared return. The two forward factors are the same Q, not an assumed
alternating return rule. -/
-- Review role: BRIDGE | SuccessiveReturnEvaluation.actual_two_return_matrix
theorem actual_two_return_matrix {s : State compact Index}
    (hs : Admitted compact Index δ ν s) :
    sharedReturn δ ν * sharedReturn δ ν = -1 := by
  rw [← hs.2.2]
  exact tangentGenerator_square hs.2.1.1 hs.2.1.2

/-- The same two evaluations on the full homogeneous carrier give
diag(-I₂,1), preserving the distinguished carrier line. -/
-- Review role: BRIDGE | SuccessiveReturnEvaluation.actual_two_full_carrier
theorem actual_two_full_carrier {s : State compact Index}
    (hs : Admitted compact Index δ ν s) :
    fullCarrier δ ν * fullCarrier δ ν =
      IntrinsicDeterminantLine.carrier (-1 : Matrix (Fin 2) (Fin 2) ℂ) 1 := by
  simp [fullCarrier, IntrinsicDeterminantLine.carrier, Matrix.fromBlocks_multiply,
    actual_two_return_matrix compact Index δ ν hs]

/-- Before any admission condition, recursively evaluating the actual action
twice composes its two kernel argument maps. The second input kernel is the
first produced state's internal kernel, not a reset copy. -/
-- Review role: BRIDGE | SuccessiveReturnEvaluation.actual_two_kernel_formula
theorem actual_two_kernel_formula (s : State compact Index) (z w : Vec) :
    ((proposal compact Index δ ν).successor
      ((proposal compact Index δ ν).successor s)).kernelIn z w =
      s.kernelIn ((sharedReturn δ ν * sharedReturn δ ν).mulVec z)
        ((sharedReturn δ ν * sharedReturn δ ν).mulVec w) := by
  change s.kernelIn ((sharedReturn δ ν).mulVec ((sharedReturn δ ν).mulVec z))
    ((sharedReturn δ ν).mulVec ((sharedReturn δ ν).mulVec w)) = _
  rw [mulVec_mulVec, mulVec_mulVec]

private theorem carried_unitary {s : State compact Index}
    (hs : Admitted compact Index δ ν s) :
    (sharedReturn δ ν).conjTranspose * sharedReturn δ ν = 1 := by
  rw [show (sharedReturn δ ν).conjTranspose = -sharedReturn δ ν from
    KernelJetGenerator.tangentGenerator_skew _ _, neg_mul,
    actual_two_return_matrix compact Index δ ν hs, neg_neg]

private theorem next_admitted {s : State compact Index}
    (hs : Admitted compact Index δ ν s) :
    Admitted compact Index δ ν ((proposal compact Index δ ν).successor s) := by
  refine ⟨?_, ⟨hs.2.1.1, ?_⟩, generator_regenerated compact Index δ ν hs⟩
  · funext z w
    change s.kernelIn _ _ = _
    rw [hs.1]
    exact kernel_unitary_invariant compact 3 _ (carried_unitary compact Index δ ν hs) z w
  · change ∑ i, Complex.normSq (((sharedReturn δ ν).mulVec s.direction) i) = 1
    rw [carried_first_direction compact Index δ ν hs]
    simpa using companion_normSq hs.2.1.1 hs.2.1.2

private theorem transport_twice (f : sectionSpan compact)
    {s : State compact Index} (hs : Admitted compact Index δ ν s) :
    sectionTransport compact (sharedReturn δ ν)
      (sectionTransport compact (sharedReturn δ ν) f) =
        sectionTransport compact (-1) f := by
  apply Subtype.ext
  funext z
  change (f : Section) ((sharedReturn δ ν).conjTranspose.mulVec
    ((sharedReturn δ ν).conjTranspose.mulVec z)) =
    (f : Section) ((-1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose.mulVec z)
  rw [mulVec_mulVec, ← conjTranspose_mul, actual_two_return_matrix compact Index δ ν hs]

/-- The second actual successor has the same internal kernel and phase,
the negative original direction, and antipodally transported content. -/
-- Review role: BRIDGE | SuccessiveReturnEvaluation.actual_two_successors
theorem actual_two_successors {s : State compact Index}
    (hs : Admitted compact Index δ ν s) :
    (proposal compact Index δ ν).successor
      ((proposal compact Index δ ν).successor s) =
      { kernelIn := s.kernelIn, phase := s.phase, direction := -s.direction,
        content := fun i => sectionTransport compact (-1) (s.content i) } := by
  have hk := (next_admitted compact Index δ ν
    (next_admitted compact Index δ ν hs)).1.trans hs.1.symm
  have hv : (sharedReturn δ ν).mulVec ((sharedReturn δ ν).mulVec s.direction) =
      -s.direction := by
    rw [mulVec_mulVec, actual_two_return_matrix compact Index δ ν hs]
    simp [neg_mulVec]
  cases s with
  | mk k p v f =>
    change State.mk _ p _ _ = State.mk k p (-v) _
    congr
    funext i
    exact transport_twice compact Index δ ν (f i) hs

/-- The content formula keeps the actual input content: the second evaluation
is f(z) ↦ f(-z), with no scalar normalization or newly chosen section. -/
-- Review role: BRIDGE | SuccessiveReturnEvaluation.actual_two_content
theorem actual_two_content {s : State compact Index}
    (hs : Admitted compact Index δ ν s) (i : Index) (z : Vec) :
    (((proposal compact Index δ ν).successor
      ((proposal compact Index δ ν).successor s)).content i : Section) z =
      (s.content i : Section) (-z) := by
  rw [actual_two_successors compact Index δ ν hs]
  simp [sectionTransport, pullback, neg_mulVec]

/-- Four actual evaluations close the whole state in this construction.
This is stronger than its already exact one-event kernel return and does
not assert a universal period for abstract DRK states. -/
-- Review role: BRIDGE | SuccessiveReturnEvaluation.actual_four_successors
theorem actual_four_successors {s : State compact Index}
    (hs : Admitted compact Index δ ν s) :
    (proposal compact Index δ ν).successor
      ((proposal compact Index δ ν).successor
        ((proposal compact Index δ ν).successor
          ((proposal compact Index δ ν).successor s))) = s := by
  rw [actual_two_successors compact Index δ ν
    (next_admitted compact Index δ ν (next_admitted compact Index δ ν hs))]
  rw [actual_two_successors compact Index δ ν hs]
  cases s with
  | mk k p v f =>
    simp only [neg_neg]
    congr
    funext i
    apply Subtype.ext
    funext z
    simp [sectionTransport, pullback, neg_mulVec]

end Drk.FPL.SuccessiveReturnEvaluation
