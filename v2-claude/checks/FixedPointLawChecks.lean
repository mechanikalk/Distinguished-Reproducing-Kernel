import Drk.Papers.NoFreeParameters
import Mathlib.Algebra.Quaternion

/-!
A two-complex-dimensional boundary response with the phase transport `i`.
Exact return holds, the realization exists, and C7 FAILS: the response is
not the line through the seed. This is the `CH³` row of the paper's table
in the only form the current development can state it. It also shows why
"the return maps the response into the absorber" cannot serve as an
independent premise: for this transport it is C7 itself.

The quaternion example at the end is the `ℍHⁿ` row: the phase generators
`i` and `j` do not commute, so C6 (`CanonicalAbsorber`) fails for any
generator set containing both. Mathlib has no octonions; the `𝕆H²` row is
the same argument with two anticommuting imaginary units.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Drk.DRK Drk.FPL
open scoped Drk.RealScalars

private abbrev Two := EuclideanSpace ℂ (Fin 2)

private instance : RKHS ℂ Two (Fin 2) ℂ where
  coeCLM := ContinuousLinearMap.pi (fun i => PiLp.proj 2 _ i)
  coeCLM_injective := by
    intro x y h
    exact PiLp.ext (fun i => congrFun h i)

private def phaseQ : Two →L[ℂ] Two := Complex.I • 1
private def seed : Two := PiLp.single 2 0 1

private theorem phase_skew : phaseQ.adjoint = -phaseQ := by
  change star (Complex.I • (1 : Two →L[ℂ] Two)) = -(Complex.I • 1)
  simp only [star_smul, star_one, Complex.star_def, Complex.conj_I]
  exact neg_smul Complex.I (1 : Two →L[ℂ] Two)

private theorem phase_returns :
    KernelTransport.ReturnsKernel (ReturnInvariant.twoTerm phaseQ 0 1) := by
  intro z w
  simp only [ReturnInvariant.twoTerm, Complex.ofReal_zero, zero_smul, Complex.ofReal_one,
    one_smul, zero_add, phaseQ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  rw [PhaseResponse.common_phase_preserves_pairing Complex.I (by simp),
    RKHS.kerFun_inner, RKHS.kerFun_apply]
  simp

private def R : ReturnRealization (Fin 2) Two :=
  ⟨phaseQ, phase_skew, 0, 1, one_ne_zero, phase_returns, seed, by simp [phaseQ, seed]⟩

private theorem top_count : Module.finrank ℂ (⊤ : Submodule ℂ Two) = 3 - 1 := by
  rw [finrank_top]
  simp [Two]

-- The realization is fine: Euler return holds with ω = 1.
example : NormedSpace.exp ((Real.pi / R.ω) • phaseQ) + 1 = 0 := R.euler_half_return

-- C7 fails for the whole response, so this is not the selected branch.
example : (⊤ : Submodule ℂ Two) ≠ R.line :=
  R.higher_dimensions_excluded ⊤ (n := 3) (by decide) top_count

-- Containment of the returned response in the line is EQUIVALENT to C7 for
-- this transport, hence false here. It is not an independent premise.
private def response : Exhaustion.ResponseData Two where
  admitted := ⊤
  absorber := Submodule.span ℂ {seed}
  absorber_le := le_top

example : ¬ (∀ x ∈ response.admitted, Complex.I • x ∈ response.absorber) := by
  rw [response.scalar_containment_iff_c7 Complex.I_ne_zero]
  exact response.higher_dimensions_excluded (n := 3) (by decide)
    (finrank_span_singleton (by simp [seed])) top_count

-- With the containment supplied anyway, the inverse identity gives C7.
example (hchannel : ∀ v ∈ response.admitted, R.T v ∈ response.absorber) : response.C7 :=
  R.c7_of_return_containment response hchannel

-- Field selection on this realization: with {phaseQ} as the generator set,
-- C6 holds and the phase algebra is ℝ[i] ≅ ℂ.
example : Module.finrank ℝ (Algebra.adjoin ℝ ({phaseQ} : Set (Two →L[ℂ] Two))) = 2 :=
  OpenObligations.phase_algebra_finrank R (Set.mem_singleton _)
    (OpenObligations.canonical_singleton R)

-- The pincer on the rank-one table, with the three exclusions supplied.
example : (1 : ℕ) = 1 :=
  OpenObligations.field_of_table (d := 1) (Or.inr (Or.inl rfl)) one_ne_zero
    (by decide) (by decide)

-- The quaternionic row: two phase generators that do not commute refute C6.
open scoped Quaternion in
private def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
open scoped Quaternion in
private def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

private theorem qi_qj_not_commute : qi * qj ≠ qj * qi := by
  intro h
  have hk := congrArg QuaternionAlgebra.imK h
  norm_num [qi, qj] at hk

open scoped Quaternion in
example : ¬ OpenObligations.CanonicalAbsorber ({qi, qj} : Set ℍ[ℝ]) :=
  OpenObligations.not_canonical_of_not_commute (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) qi_qj_not_commute

-- The count is computed on the ball chart: horizontal dimension m in ℂ^(m+1).
example : Module.finrank ℂ (KernelBoundaryResponse.horizontal
    (KernelBoundaryResponse.center 2 (1 / 2))) = 2 :=
  ChartDimension.horizontal_center_finrank (by norm_num)

-- C7 on the ball chart holds exactly in complex dimension two.
example (m : ℕ) (u : KernelBoundaryResponse.Chart m) (hu : u ≠ 0)
    (hmem : u ∈ KernelBoundaryResponse.horizontal (KernelBoundaryResponse.center m (1 / 2))) :
    KernelBoundaryResponse.horizontal (KernelBoundaryResponse.center m (1 / 2)) =
      Submodule.span ℂ {u} ↔ m + 1 = 2 :=
  ChartDimension.horizontal_eq_line_iff (by norm_num) hu hmem

-- A closed history on the ℂ² chart with the horizontal subspace as its
-- admitted response: n = 2 with no count hypothesis.
private instance : RKHS ℂ (KernelBoundaryResponse.Chart 1) (Fin 2) ℂ :=
  inferInstanceAs (RKHS ℂ Two (Fin 2) ℂ)

example (C : ClosedHistory (Fin 2) (KernelBoundaryResponse.Chart 1))
    (hadm : C.admitted = KernelBoundaryResponse.horizontal
      (KernelBoundaryResponse.center 1 (1 / 2))) : 1 + 1 = 2 :=
  ChartDimension.ClosedHistory.chart_dimension C (by norm_num) hadm

-- Selection on the ℂ² chart with no C7 and no count hypothesis: the
-- closure-generated response of the phase return IS the horizontal subspace.
private def GP : ClosureProposal (Fin 2 → Fin 2 → ℂ) (KernelBoundaryResponse.Chart 1) where
  kernel := fun _ _ => 1
  kernel_ne_zero := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  properlyCarries := fun _ s => s ≠ 0
  action := fun s => some (fun _ _ => 1, Complex.I • s)

private theorem seed_horizontal_center :
    KernelBoundaryResponse.seed 0 ∈
      KernelBoundaryResponse.horizontal (KernelBoundaryResponse.center 1 (1 / 2)) := by
  rw [KernelBoundaryResponse.mem_horizontal]
  simp [KernelBoundaryResponse.center, KernelBoundaryResponse.seed,
    EuclideanSpace.inner_single_left]

example : GeneratedResponse.generatedResponse GP (Complex.I • 1) (by simp)
      (KernelBoundaryResponse.seed 0) (KernelBoundaryResponse.seed_ne_zero 0)
      (fun x => rfl) (fun x => rfl) (fun _ h => h) =
    KernelBoundaryResponse.horizontal (KernelBoundaryResponse.center 1 (1 / 2)) :=
  (GeneratedResponse.selection_on_chart GP (Complex.I • 1) (by simp)
    (KernelBoundaryResponse.seed 0) (KernelBoundaryResponse.seed_ne_zero 0)
    (fun x => rfl) (fun x => rfl) (fun _ h => h) (by norm_num) seed_horizontal_center).mpr rfl

-- The bidisk row, as a contradiction. The holomorphic sectional curvature
-- of the bidisk at the origin is a nonconstant function of direction:
-- proportional to |v₁|⁴ + |v₂|⁴ on the unit sphere, equal to 1 at e₁ and
-- 1/2 at (e₁ + e₂)/√2. Let S be its full symmetry group (every isometry
-- equivalence preserving that profile). The profile is then equivariant,
-- so it is a curvature datum for S, and its nonconstancy refutes C6 for S:
-- no such geometry has a seed with no angular invariants.
private def bidiscProfile (v : Two) : ℝ := ‖v 0‖ ^ 4 + ‖v 1‖ ^ 4

private def bidiscSymmetries : Set (Two ≃ₗᵢ[ℂ] Two) :=
  {g | ∀ v, bidiscProfile (g v) = bidiscProfile v}

private def bidiscCurvature : Classification.CurvatureData bidiscSymmetries where
  curv := fun _ v => -2 * bidiscProfile v
  equivariant := fun g hg _ v => by
    have hg' : ∀ v, bidiscProfile (g v) = bidiscProfile v := hg
    rw [hg' v]

private def e₁ : Two := PiLp.single 2 0 1
private def w : Two := PiLp.single 2 0 ((3 / 5 : ℝ) : ℂ) + PiLp.single 2 1 ((4 / 5 : ℝ) : ℂ)

private theorem e₁_apply : e₁ 0 = 1 ∧ e₁ 1 = 0 := by simp [e₁]
private theorem w_apply : w 0 = ((3 / 5 : ℝ) : ℂ) ∧ w 1 = ((4 / 5 : ℝ) : ℂ) := by simp [w]

private theorem e₁_norm : ‖e₁‖ = 1 := by simp [e₁]

private theorem w_norm : ‖w‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, w_apply.1, w_apply.2]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
  rw [show ((3 / 5 : ℝ)) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 by norm_num]
  exact Real.sqrt_one

-- Curvature computed from the ball kernel is equivariant under every
-- isometry equivalence by construction: no "isometries preserve curvature"
-- input. `kernel_isometry` is the kernel-preservation fact it consumes.
private def ballCurvature (Ψ : (ℂ → ℂ → ℂ) → ℝ) :
    Classification.CurvatureData (Set.univ : Set (Two ≃ₗᵢ[ℂ] Two)) :=
  Classification.CurvatureData.ofKernel Set.univ (KernelBoundaryResponse.kernel 2) Ψ
    (fun g _ z w => KernelBoundaryResponse.kernel_isometry 2 g z w)

example (Ψ : (ℂ → ℂ → ℂ) → ℝ) (g : Two ≃ₗᵢ[ℂ] Two) (x v : Two) :
    (ballCurvature Ψ).curv (g x) (g v) = (ballCurvature Ψ).curv x v :=
  (ballCurvature Ψ).equivariant g (Set.mem_univ g) x v

-- Selection with no ball: on any two-dimensional state space the generated
-- line is the jet-horizontal subspace of a nonzero first-order response.
example : GeneratedResponse.generatedResponse GP (Complex.I • 1) (by simp)
      (KernelBoundaryResponse.seed 0) (KernelBoundaryResponse.seed_ne_zero 0)
      (fun x => rfl) (fun x => rfl) (fun _ h => h) =
    ChartDimension.jetHorizontal (innerSL ℂ (KernelBoundaryResponse.center 1 (1 / 2))) :=
  (GeneratedResponse.selection_of_jet GP (Complex.I • 1) (by simp)
    (KernelBoundaryResponse.seed 0) (KernelBoundaryResponse.seed_ne_zero 0)
    (fun x => rfl) (fun x => rfl) (fun _ h => h)
    (by
      intro h
      have := congrArg (fun f : Two →L[ℂ] ℂ => f (KernelBoundaryResponse.center 1 (1 / 2))) h
      simp [KernelBoundaryResponse.center] at this)
    seed_horizontal_center).mpr (by simp)

-- No seed of the bidisk profile's symmetry group has "no angular invariants".
example (u : Two) : ¬ Classification.TwoPointHomogeneous bidiscSymmetries u :=
  Classification.not_twoPoint_of_nonconstant_curvature bidiscCurvature u
    e₁_norm w_norm (by
      simp only [bidiscCurvature, bidiscProfile, e₁_apply.1, e₁_apply.2, w_apply.1, w_apply.2,
        Complex.norm_real, Real.norm_eq_abs]
      norm_num)

#print axioms Classification.transitive_of_phases
#print axioms Classification.invariant_const_of_twoPoint
#print axioms Classification.not_twoPoint_of_nonconstant
#print axioms Classification.irreducible_of_twoPoint
#print axioms Classification.curv_isotropy_invariant
#print axioms Classification.constant_curvature_of_closure
#print axioms Classification.not_twoPoint_of_nonconstant_curvature
#print axioms ChartDimension.jetHorizontal_finrank
#print axioms ChartDimension.line_eq_jetHorizontal_iff
#print axioms GeneratedResponse.selection_of_jet
#print axioms Classification.complexHyperbolicPlane_of_closure
#print axioms ChartDimension.horizontal_eq_orthogonal
#print axioms ChartDimension.horizontal_finrank
#print axioms ChartDimension.horizontal_center_finrank
#print axioms ChartDimension.horizontal_eq_line_iff
#print axioms ChartDimension.ClosedHistory.chart_dimension
#print axioms ChartDimension.no_closedHistory_of_ne_two
#print axioms Exhaustion.ResponseData.c7_of_return_identity
#print axioms Exhaustion.ResponseData.scalar_containment_iff_c7
#print axioms ReturnRealization.higher_dimensions_excluded
#print axioms OpenObligations.vertical_pos
#print axioms OpenObligations.multiples_of_canonical
#print axioms OpenObligations.commute_of_canonical
#print axioms OpenObligations.not_canonical_of_not_commute
#print axioms OpenObligations.adjoin_eq_of_canonical
#print axioms OpenObligations.field_of_table
