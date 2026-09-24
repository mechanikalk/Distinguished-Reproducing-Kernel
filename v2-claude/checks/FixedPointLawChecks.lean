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

-- C6 on the horizontal subspace is SATISFIABLE (the earlier version was
-- not): at the basepoint e₀ of ℂ², the horizontal subspace is ℂ·e₁ and the
-- diagonal isometries diag(1, c) fix e₀ and act transitively on its unit
-- vectors.
private def e₀ : Two := PiLp.single 2 0 1

private def rot (c : ℂ) (hc : ‖c‖ = 1) : ℂ ≃ₗᵢ[ℂ] ℂ :=
  (LinearEquiv.smulOfNeZero ℂ ℂ c (GeneratedResponse.ne_zero_of_norm_one hc)).isometryOfInner
    (fun x y => by
      have h1 : star c * c = 1 := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
        norm_num
      exact PhaseResponse.common_phase_preserves_pairing c h1 x y)

private theorem rot_apply (c : ℂ) (hc : ‖c‖ = 1) (x : ℂ) : rot c hc x = c * x := rfl

private def diagIso (c : ℂ) (hc : ‖c‖ = 1) : Two ≃ₗᵢ[ℂ] Two :=
  LinearIsometryEquiv.piLpCongrRight 2 ![LinearIsometryEquiv.refl ℂ ℂ, rot c hc]

private theorem diagIso_apply (c : ℂ) (hc : ‖c‖ = 1) (v : Two) :
    diagIso c hc v 0 = v 0 ∧ diagIso c hc v 1 = c * v 1 := by
  constructor <;> simp [diagIso, LinearIsometryEquiv.piLpCongrRight_apply, rot_apply]

private theorem diagIso_fix (c : ℂ) (hc : ‖c‖ = 1) : diagIso c hc e₀ = e₀ := by
  ext i
  fin_cases i
  · simpa using (diagIso_apply c hc e₀).1
  · simpa [e₀] using (diagIso_apply c hc e₀).2

private abbrev W₀ : Submodule ℂ Two := ChartDimension.jetHorizontal (innerSL ℂ e₀)

private theorem mem_W₀ (v : Two) : v ∈ W₀ ↔ v 0 = 0 := by
  change inner ℂ e₀ v = 0 ↔ _
  simp [e₀, EuclideanSpace.inner_single_left]

private theorem norm_coord_one (v : Two) (hv0 : v 0 = 0) (h : ‖v‖ = 1) : ‖v 1‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hv0, norm_zero] at h
  have h2 : ‖v 1‖ ^ 2 = 1 := by
    have := Real.sqrt_eq_one.mp h
    simpa using this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

private theorem twoPoint_W₀ :
    Classification.TwoPointHomogeneousOn (Set.univ : Set (Two ≃ₗᵢ[ℂ] Two)) e₀ W₀ := by
  intro v hv w hw hv1 hw1
  rw [mem_W₀] at hv hw
  have hv' := norm_coord_one v hv hv1
  have hw' := norm_coord_one w hw hw1
  have hvne : v 1 ≠ 0 := GeneratedResponse.ne_zero_of_norm_one hv'
  have hc : ‖w 1 / v 1‖ = 1 := by rw [norm_div, hv', hw']; norm_num
  refine ⟨diagIso (w 1 / v 1) hc, ⟨Set.mem_univ _, diagIso_fix _ _⟩, ?_⟩
  ext i
  fin_cases i
  · simpa [hv, hw] using (diagIso_apply (w 1 / v 1) hc v).1
  · show diagIso (w 1 / v 1) hc v 1 = w 1
    rw [(diagIso_apply (w 1 / v 1) hc v).2, div_mul_cancel₀ _ hvne]

-- Naturality of admission for the whole horizontal subspace at e₀.
private theorem natural_W₀ : Classification.Natural (Set.univ : Set (Two ≃ₗᵢ[ℂ] Two)) e₀ W₀ := by
  intro g hg v hv
  rw [mem_W₀] at hv ⊢
  have h : inner ℂ e₀ (g v) = inner ℂ e₀ v := by
    conv_lhs => rw [← hg.2]
    exact g.inner_map_map e₀ v
  have hv' : inner ℂ e₀ v = 0 := by simpa [e₀, EuclideanSpace.inner_single_left] using hv
  have hgv : inner ℂ e₀ (g v) = 0 := h.trans hv'
  simpa [e₀, EuclideanSpace.inner_single_left] using hgv

private theorem innerSL_e₀_ne_zero : innerSL ℂ e₀ ≠ 0 := by
  intro h
  have h1 : inner ℂ e₀ e₀ = 0 := by
    simpa using congrArg (fun f : Two →L[ℂ] ℂ => f e₀) h
  rw [inner_self_eq_zero] at h1
  exact (by simp [e₀] : e₀ ≠ 0) h1

private def e₁ : Two := PiLp.single 2 1 1

private theorem e₁_mem_W₀ : e₁ ∈ W₀ := by
  rw [mem_W₀]
  simp [e₁]

-- The corrected dimension theorem on ℂ²: C5, C6 on the horizontal subspace,
-- naturality, and C7 as the single horizontal line through e₁.
example : Module.finrank ℂ Two = 2 :=
  Classification.dimension_two_of_single_channel innerSL_e₀_ne_zero twoPoint_W₀ natural_W₀
    le_rfl (u := e₁) (by simp [e₁])
    ((ChartDimension.line_eq_jetHorizontal_iff innerSL_e₀_ne_zero (by simp [e₁]) e₁_mem_W₀).mpr
      (by simp)).symm

-- The ℂ³ row: the horizontal subspace at e₀ has dimension two, so no single
-- line exhausts it. Every clause but C7 can hold there.
private abbrev Three := EuclideanSpace ℂ (Fin 3)
private def f₀ : Three := PiLp.single 2 0 1

private theorem innerSL_f₀_ne_zero : innerSL ℂ f₀ ≠ 0 := by
  intro h
  have h1 : inner ℂ f₀ f₀ = 0 := by
    simpa using congrArg (fun f : Three →L[ℂ] ℂ => f f₀) h
  rw [inner_self_eq_zero] at h1
  exact (by simp [f₀] : f₀ ≠ 0) h1

example (u : Three) (hu : u ≠ 0) :
    ChartDimension.jetHorizontal (innerSL ℂ f₀) ≠ Submodule.span ℂ {u} :=
  Classification.no_single_channel_of_finrank_ge_two (by
    rw [ChartDimension.jetHorizontal_finrank innerSL_f₀_ne_zero]
    simp) hu

#print axioms Classification.jetHorizontal_natural
#print axioms Classification.invariant_const_of_twoPointOn
#print axioms Classification.not_twoPointOn_of_nonconstant
#print axioms Classification.horizontal_eq_line_of_single_channel
#print axioms Classification.dimension_two_of_single_channel
#print axioms Classification.no_single_channel_of_finrank_ge_two
#print axioms Classification.curv_isotropy_invariant
#print axioms Classification.kernel_line_functional_const
#print axioms ChartDimension.jetHorizontal_finrank
#print axioms ChartDimension.line_eq_jetHorizontal_iff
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
