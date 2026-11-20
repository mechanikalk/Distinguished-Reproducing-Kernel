import Drk.Papers.NoFreeParameters.KernelGeometryBridge

/-! End-to-end checks on a nonidentity canonical return. Its scalar
conclusions are PROVED below; no covering, chart, metric compatibility,
section covariance or scalar-conclusion hypothesis is supplied to the test. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.DRK Drk.FPL Filter
open KernelGeometryBridge KernelGeometryCover KernelBoundaryResponse

private abbrev H := Chart 1
local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v

private def Q : H →L[ℂ] H := Complex.I • 1

private theorem q_skew : Q.adjoint = -Q := by
  change star Q = -Q
  calc
    star Q = (-Complex.I) • (1 : H →L[ℂ] H) := by simp [Q, star_smul]
    _ = -Q := neg_smul Complex.I (1 : H →L[ℂ] H)

private theorem q_square : Q * Q = (-(1 ^ 2 : ℝ) : ℂ) • 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change Complex.I • (Complex.I • v) = (-(1 ^ 2 : ℝ) : ℂ) • v
  rw [smul_smul]
  norm_num [← pow_two, Complex.I_sq]

private theorem q_real_square : Q * Q = (-(1 ^ 2 : ℝ)) • (1 : H →L[ℂ] H) := by
  rw [q_square]
  apply ContinuousLinearMap.ext
  intro v
  change (-(1 ^ 2 : ℝ) : ℂ) • v = (-(1 ^ 2 : ℝ)) • v
  simp only [one_pow, Complex.ofReal_one, neg_one_smul]

private theorem scalar : ConjunctiveReturn.ScalarConclusions Q (point 1) 0 1 := by
  have hpoint : point 1 ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : H => x 0) h
    norm_num [point] at h0
  refine ⟨q_skew, ?_, 1, zero_lt_one, q_square, by norm_num, ?_, ?_, ?_⟩
  · change Complex.I • point 1 ≠ 0
    exact smul_ne_zero Complex.I_ne_zero hpoint
  · exact ConjunctiveReturn.generated_algebra_dimension Q zero_lt_one q_real_square
  · exact ConjunctiveReturn.euler_half_return Q zero_lt_one q_real_square
  · exact ConjunctiveReturn.positive_full_return Q zero_lt_one q_real_square

-- The canonical point map really is multiplication by i, with inverse -i.
example (v : H) : linearReturn scalar v = Complex.I • v := by
  simp [ReturnInvariant.twoTerm, Q]

example (v : H) : (linearReturn scalar).symm v = -Complex.I • v := by
  simp [ReturnInvariant.twoTerm, Q]

example : IsCoveringMap (CH2Return scalar) := (CH2Return_covering scalar).2.1

example (z w : CH2Ball) :
    CH2Kernel (CH2Return scalar z) (CH2Return scalar w) = CH2Kernel z w :=
  CH2Return_kernel scalar z w

example (z w : CH2Ball) :
    CH2Distance (CH2Return scalar z) (CH2Return scalar w) = CH2Distance z w :=
  CH2Return_distance scalar z w

-- Nonzero points evolve, so this is not a disguised identity map.
example (z : CH2Ball) (hz : z.val ≠ 0) : CH2Return scalar z ≠ z := by
  intro h
  have he := congrArg Subtype.val h
  change ReturnInvariant.twoTerm Q 0 1 z.val = z.val at he
  have he' : Complex.I • z.val = (1 : ℂ) • z.val := by
    simpa [ReturnInvariant.twoTerm, Q] using he
  have hc := smul_left_injective ℂ hz he'
  have him := congrArg Complex.im hc
  norm_num at him

-- The function-level section equation uses that same return and its inverse.
example (z : CH2Ball) :
    (fun w : CH2Ball => CH2Kernel w (CH2Return scalar z)) =
      (fun w : CH2Ball => CH2Kernel ((CH2Return scalar).symm w) z) :=
  ballReturn_kernelSection (linearReturn scalar) 2 z

-- Recursive kernels are fixed even with a potentially different operator
-- at each stage; the theorem is not restricted to constant iterates.
example (Qn : ℕ → H →L[ℂ] H) (un : ℕ → H) (a b : ℕ → ℝ)
    (h : ∀ n, ConjunctiveReturn.ScalarConclusions (Qn n) (un n) (a n) (b n)) (n : ℕ) :
    IsCoveringMap (ballEvolution (fun k => linearReturn (h k)) n) :=
  (CH2_recursive_covering Qn un a b h n).1

-- Connect the concrete rotation to the EXISTING admitted action, rather
-- than introduce a new definition of a whole state or proper carriage.
example {K : Type*} [Zero K] (P : ClosureProposal K H)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (hact : ∀ s, D.admitted s → P.action s = some (P.kernel, Complex.I • s)) (n : ℕ) :
    IsCoveringMap ((admittedReturn P D B)^[n]) := by
  apply admitted_recursive_covering_of_scalar_action P D B scalar
  intro s hs
  simpa [ReturnInvariant.twoTerm, Q] using hact s hs

-- Exercise Step 05 on a nonidentity rotation. These are local test fixtures
-- for the abstract closure interface, not a claim of intrinsic DRK generation.
-- Neither differentiability nor ScalarConclusions is supplied to the tests.
private def rotationProposal : ClosureProposal ℝ H where
  kernel := 1
  kernel_ne_zero := one_ne_zero
  properlyCarries := fun _ _ => True
  action := fun z => some (1, Complex.I • z)

private def rotationDomain : rotationProposal.AdmittedDomain where
  admitted := fun _ => True
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun _ => trivial
  prior := by
    intro z _
    refine ⟨-Complex.I • z, trivial, ?_⟩
    simp [ClosureProposal.ExactReturn, rotationProposal, smul_smul, Complex.I_mul_I]

private theorem rotationBranch : rotationDomain.ReproductiveBranch :=
  ⟨⟨0, trivial⟩, fun {s} _ => ⟨Complex.I • s, trivial, rfl, trivial⟩⟩

example (s : H) : WholeStateResponse.response rotationProposal s = Q.restrictScalars ℝ := by
  have h := actual_hasFDerivAt_of_twoTerm_action rotationProposal
    (Q := Q) (a := 0) (b := 1) (s := s)
    (Eventually.of_forall (fun x => by simp [rotationProposal, ReturnInvariant.twoTerm, Q]))
  simpa [WholeStateResponse.response, ReturnInvariant.twoTerm] using h.fderiv

example (s v : H) (n : ℕ) :
    RecursiveResponse.AdmittedVariation rotationProposal rotationDomain
      (RecursiveResponse.orbit rotationProposal n s)
      (RecursiveResponse.transport rotationProposal n s v) := by
  apply admitted_variation_iterate_of_twoTerm_action rotationProposal rotationDomain
    rotationBranch (Q := Q) (a := 0) (b := 1)
  · intro x _
    exact Eventually.of_forall (fun y => by
      simp [rotationProposal, ReturnInvariant.twoTerm, Q])
  · refine ⟨fun t : ℝ => s + t • v, by simp, ?_, Eventually.of_forall (fun _ => trivial)⟩
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add s

-- A concrete whole state has the canonical kernel as its first field,
-- a nonzero carried vector, and an evolving integer. Its actual update
-- rotates the vector and increments the integer. It is never a fixed state.
-- This realizes the carriage/symmetry bridge, not all DRK selection clauses.
private abbrev Whole := (CH2Ball → CH2Ball → ℂ) × (H × ℤ)
private def origin : CH2Ball := ⟨0, by simp⟩

private def wholeProposal : ClosureProposal (CH2Ball → CH2Ball → ℂ) Whole where
  kernel := CH2Kernel
  kernel_ne_zero := by
    intro h
    have he := congrFun (congrFun h origin) origin
    norm_num [CH2Kernel, kernel, origin] at he
  properlyCarries := fun k s => s.1 = k ∧ s.2.1 ≠ 0
  action := fun s => some (CH2Kernel, (CH2Kernel, (linearReturn scalar s.2.1, s.2.2 + 1)))

private def wholeDomain : wholeProposal.AdmittedDomain where
  admitted := fun s => s.1 = CH2Kernel ∧ s.2.1 ≠ 0
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun hs => hs
  prior := by
    rintro ⟨k, v, n⟩ ⟨hk, hv⟩
    change k = CH2Kernel at hk
    subst k
    refine ⟨(CH2Kernel, ((linearReturn scalar).symm v, n - 1)), ⟨rfl, ?_⟩, ?_⟩
    · intro h
      apply hv
      calc
        v = linearReturn scalar ((linearReturn scalar).symm v) :=
          ((linearReturn scalar).apply_symm_apply v).symm
        _ = linearReturn scalar 0 := congrArg (linearReturn scalar) h
        _ = 0 := map_zero _
    · change some (CH2Kernel, (CH2Kernel,
        (linearReturn scalar ((linearReturn scalar).symm v), n - 1 + 1))) =
        some (CH2Kernel, (CH2Kernel, (v, n)))
      rw [(linearReturn scalar).apply_symm_apply, sub_add_cancel]

private def wholeCarriage : KernelCarriage wholeProposal where
  kernelIn := Prod.fst
  carried := fun hs => hs.1

private theorem wholeBranch : wholeDomain.ReproductiveBranch := by
  have hpoint : point 1 ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : H => x 0) h
    norm_num [point] at h0
  refine ⟨⟨(CH2Kernel, (point 1, 0)), rfl, hpoint⟩, ?_⟩
  intro s hs
  refine ⟨(CH2Kernel, (linearReturn scalar s.2.1, s.2.2 + 1)), hs, rfl, rfl, ?_⟩
  intro h
  apply hs.2
  exact (linearReturn scalar).injective (by simpa using h)

private theorem whole_changes (s : Whole) : wholeProposal.successor s ≠ s := by
  intro h
  have hn : s.2.2 + 1 = s.2.2 := congrArg (fun t : Whole => t.2.2) h
  omega

-- The already proved CH2 symmetry now applies to the kernel INSIDE every
-- state of the actual history, not to an unrelated scalar kernel parameter.
example {s : Whole} (hs : wholeDomain.admitted s) (n : ℕ) :
    KernelCarriage.Symmetry
      (wholeCarriage.value (fun k => k) ((wholeProposal.successor^[n]) s))
      (CH2Return scalar) :=
  carried_CH2_recursive_symmetry wholeProposal wholeCarriage wholeDomain wholeBranch
    rfl hs scalar n

-- The same carried kernel's distance readout is invariant under that rotation.
example {s : Whole} (hs : wholeDomain.admitted s) (z w : CH2Ball) :
    let K := wholeCarriage.value (fun k => k) s
    let f := CH2Return scalar
    CH2MetricReadout (K (f z) (f z)) (K (f z) (f w)) (K (f w) (f z)) (K (f w) (f w)) =
      CH2MetricReadout (K z z) (K z w) (K w z) (K w w) := by
  apply wholeCarriage.readout_invariant (fun k => k) wholeDomain hs
  exact CH2Return_kernel scalar

-- Carriage rejects a state with no non-kernel vector content in this model.
example (n : ℤ) : ¬ wholeDomain.admitted (CH2Kernel, (0, n)) := by
  simp [wholeDomain]

#print axioms gram_of_scalar_conclusions
#print axioms linearReturn
#print axioms actual_hasFDerivAt_of_twoTerm_action
#print axioms admitted_variation_iterate_of_twoTerm_action
#print axioms actual_local_geometry_of_scalar_action
#print axioms admitted_isometry_of_scalar_action
#print axioms admitted_covering_of_scalar_action
#print axioms admitted_recursive_covering_of_scalar_action
#print axioms admitted_covering_of_stable_presentations
#print axioms ballReturn
#print axioms ballReturn_localHomeomorph
#print axioms ballReturn_covering
#print axioms ballReturn_kernel
#print axioms ballReturn_kernelJet
#print axioms ballReturn_readout
#print axioms ballReturn_kernelSection
#print axioms ballEvolution_covering
#print axioms ballEvolution_kernel
#print axioms CH2Return_kernel
#print axioms CH2Return_distance
#print axioms CH2Return_covering
#print axioms CH2_recursive_covering
#print axioms scalar
#print axioms carried_isometry_of_kernel_symmetry
#print axioms carried_CH2_symmetry
#print axioms carried_CH2_recursive_symmetry
#print axioms wholeBranch
#print axioms whole_changes
