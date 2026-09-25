import Drk.Papers.NoFreeParameters.Classification
import Drk.Papers.NoFreeParameters.EulerAlgebra
import Drk.Papers.NoFreeParameters.BallReproduction
import Drk.Papers.NoFreeParameters.BalancedTransport

/-!
Working the proof backwards: assume `CH²` and check that it satisfies the
clauses, one by one, in the centered chart `ℂ²` with the ball kernel
`(1 − ⟨w,z⟩)^{−3}` at the basepoint `p = (ρ, 0)`.

Proved here, on this model:

- C2 (exact return, formula level): the phase transport and every isometry
  equivalence preserve the kernel (`c2_phase`, `c2_isometry`).
- Euler: the geometric generator `κ·i` squares to `−κ²`, so the return
  flow has the half-return `exp((π/κ)Q) + 1 = 0` (`euler`).
- C5: the first-order response at `p` is nonzero (`r_ne_zero`); its kernel
  is the horizontal subspace `W = ℂ·e₁` of dimension one (`count`); the
  phase channel's orbit of `p` produces the vertical line `ℂ·p`
  (`c5_vertical_line`), which meets `W` only in `0` (`vertical_meets_horizontal`).
- C6: the isotropy of `p` (the diagonal isometries `diag(1, c)`) is
  transitive on unit vectors of `W` (`c6`), and admission is natural under
  it (`natural`).
- C7: the admitted horizontal response IS the single line `ℂ·seed`
  (`c7`), computed from the kernel, not assumed. On `W` the phase transport
  factors through one complex amplitude (`transport_factors`): here the
  residue-absorption and phase-transport readings of the return coincide,
  because `W` is a line. That is why `CH²` cannot distinguish them.
- Dimension: the corrected theorem returns `dim H = 2` on this model
  (`dimension`), a consistency check that the clauses are jointly
  satisfiable.
- Contrast `CH³`: the horizontal subspace has dimension two, so C7 fails
  (`ch3_fails_c7`), while the kernel is still preserved.

- C4: the integral reproduction `∫_{B²} K(z,ζ)K(ζ,w) dV = (π²/2) K(z,w)`
  under the raw volume of the ball (`c4`), proved in `BallReproduction` on
  `ℂ × ℂ` and transported to the chart by the coordinate identification of
  the kernel (`kernel_eq_ball_kernel`). With it every clause of the datum,
  as formalized, holds on `CH²`: the existence half of FPL-007 is in Lean.
  Uniqueness (that nothing else satisfies the clauses) is a separate
  obligation and is not claimed here. `scripts/check_ball_family.py`
  remains as the independent numerical check.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CH2Model

open Drk.DRK KernelBoundaryResponse Classification ChartDimension GeneratedResponse

/-- The centered chart of `CH²`. -/
abbrev H := Chart 1

section Basepoint

variable {ρ : ℝ}

/-- The first-order response functional of the ball kernel at `p = (ρ, 0)`. -/
def r (ρ : ℝ) : H →L[ℂ] ℂ := innerSL ℂ (center 1 ρ)

theorem horizontal_eq (ρ : ℝ) : horizontal (center 1 ρ) = jetHorizontal (r ρ) := rfl

theorem center_ne_zero' (hρ : ρ ≠ 0) : center 1 ρ ≠ 0 := ChartDimension.center_ne_zero hρ

/-- C5: nonzero first-order response at the basepoint. -/
theorem r_ne_zero (hρ : ρ ≠ 0) : r ρ ≠ 0 := by
  intro h
  have h1 : inner ℂ (center 1 ρ) (center 1 ρ) = 0 := by
    simpa [r] using congrArg (fun f : H →L[ℂ] ℂ => f (center 1 ρ)) h
  rw [inner_self_eq_zero] at h1
  exact center_ne_zero' hρ h1

/-- The count: the horizontal subspace at `p` has complex dimension one. -/
theorem count (hρ : ρ ≠ 0) : Module.finrank ℂ (horizontal (center 1 ρ)) = 1 :=
  horizontal_center_finrank hρ

end Basepoint

section Return

/-- C2, formula level: the phase transport preserves the ball kernel. -/
theorem c2_phase (κ t : ℝ) (z w : H) :
    kernel 2 (geometricFlow κ t z) (geometricFlow κ t w) = kernel 2 z w :=
  kernel_geometricFlow 2 κ t z w

/-- C2, formula level: every isometry equivalence preserves the ball kernel. -/
theorem c2_isometry (U : H ≃ₗᵢ[ℂ] H) (z w : H) : kernel 2 (U z) (U w) = kernel 2 z w :=
  kernel_isometry 2 U z w

theorem generator_square (κ : ℝ) :
    geometricGenerator (H := H) κ * geometricGenerator κ = (-(κ ^ 2)) • (1 : H →L[ℂ] H) := by
  apply ContinuousLinearMap.ext
  intro v
  change ((κ : ℂ) * Complex.I) • (((κ : ℂ) * Complex.I) • v) = (-(κ ^ 2)) • v
  rw [smul_smul, show ((κ : ℂ) * Complex.I) * ((κ : ℂ) * Complex.I) = ((-(κ ^ 2) : ℝ) : ℂ) by
    push_cast; ring_nf; simp [Complex.I_sq]]
  rfl

/-- Euler on the geometric generator: the half-return of the phase flow. -/
theorem euler {κ : ℝ} (hκ : 0 < κ) :
    NormedSpace.exp ((Real.pi / κ) • geometricGenerator (H := H) κ) + 1 = 0 :=
  EulerAlgebra.euler_half_return _ hκ (generator_square κ)

end Return

section Isotropy

/-- Multiplication by a unit phase on one coordinate, as a linear isometry
equivalence of `ℂ`. -/
def phaseRot (c : ℂ) (hc : ‖c‖ = 1) : ℂ ≃ₗᵢ[ℂ] ℂ :=
  (LinearEquiv.smulOfNeZero ℂ ℂ c (ne_zero_of_norm_one hc)).isometryOfInner
    (fun x y => by
      have h1 : star c * c = 1 := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
        norm_num
      exact PhaseResponse.common_phase_preserves_pairing c h1 x y)

theorem phaseRot_apply (c : ℂ) (hc : ‖c‖ = 1) (x : ℂ) : phaseRot c hc x = c * x := rfl

/-- The isotropy element `diag(1, c)` of the basepoint `(ρ, 0)`. -/
def diagIso (c : ℂ) (hc : ‖c‖ = 1) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.piLpCongrRight 2 ![LinearIsometryEquiv.refl ℂ ℂ, phaseRot c hc]

theorem diagIso_apply (c : ℂ) (hc : ‖c‖ = 1) (v : H) :
    diagIso c hc v 0 = v 0 ∧ diagIso c hc v 1 = c * v 1 := by
  constructor <;> simp [diagIso, LinearIsometryEquiv.piLpCongrRight_apply, phaseRot_apply]

theorem diagIso_fixes_center (c : ℂ) (hc : ‖c‖ = 1) (ρ : ℝ) :
    diagIso c hc (center 1 ρ) = center 1 ρ := by
  ext i
  fin_cases i
  · simpa using (diagIso_apply c hc (center 1 ρ)).1
  · simpa [center] using (diagIso_apply c hc (center 1 ρ)).2

theorem norm_coord_one {ρ : ℝ} (hρ : ρ ≠ 0) (v : H) (hv : v ∈ horizontal (center 1 ρ))
    (h : ‖v‖ = 1) : ‖v 1‖ = 1 := by
  have hv0 := (center_horizontal_iff 1 hρ v).mp hv
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hv0, norm_zero] at h
  have h2 : ‖v 1‖ ^ 2 = 1 := by
    have := Real.sqrt_eq_one.mp h
    simpa using this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

/-- C6: the isotropy of the basepoint is transitive on unit horizontal directions. -/
theorem c6 {ρ : ℝ} (hρ : ρ ≠ 0) :
    TwoPointHomogeneousOn (Set.univ : Set (H ≃ₗᵢ[ℂ] H)) (center 1 ρ) (horizontal (center 1 ρ)) := by
  intro v hv w hw hv1 hw1
  have hv' := norm_coord_one hρ v hv hv1
  have hw' := norm_coord_one hρ w hw hw1
  have hv0 := (center_horizontal_iff 1 hρ v).mp hv
  have hw0 := (center_horizontal_iff 1 hρ w).mp hw
  have hvne : v 1 ≠ 0 := ne_zero_of_norm_one hv'
  have hc : ‖w 1 / v 1‖ = 1 := by rw [norm_div, hv', hw']; norm_num
  refine ⟨diagIso (w 1 / v 1) hc, ⟨Set.mem_univ _, diagIso_fixes_center _ _ ρ⟩, ?_⟩
  ext i
  fin_cases i
  · simpa [hv0, hw0] using (diagIso_apply (w 1 / v 1) hc v).1
  · show diagIso (w 1 / v 1) hc v 1 = w 1
    rw [(diagIso_apply (w 1 / v 1) hc v).2, div_mul_cancel₀ _ hvne]

/-- Naturality: the isotropy of the basepoint preserves the horizontal subspace. -/
theorem natural (ρ : ℝ) :
    Natural (Set.univ : Set (H ≃ₗᵢ[ℂ] H)) (center 1 ρ) (horizontal (center 1 ρ)) := by
  intro g hg v hv
  have := (horizontal_isometry g (center 1 ρ) v).mpr hv
  rwa [hg.2] at this

end Isotropy

section Exhaustion

variable {ρ : ℝ}

/-- C7, computed: the horizontal response at the basepoint is the single
line through the seed. -/
theorem c7 (hρ : ρ ≠ 0) : horizontal (center 1 ρ) = Submodule.span ℂ {seed 0} :=
  centered_two_response_c7 hρ

/-- On `W` the phase transport factors through one complex amplitude
`v ↦ c · v 1`: residue absorption and phase transport coincide here. -/
theorem transport_factors (hρ : ρ ≠ 0) (c : ℂ) :
    ∀ v ∈ horizontal (center 1 ρ), c • v = (c * v 1) • seed 0 := by
  intro v hv
  rw [mul_smul, centered_two_factorization hρ v hv]

/-- The corrected dimension theorem, instantiated on the model: consistent. -/
theorem dimension (hρ : ρ ≠ 0) : Module.finrank ℂ H = 2 :=
  dimension_two_of_single_channel (r_ne_zero hρ) (c6 hρ) (natural ρ) le_rfl
    (seed_ne_zero 0) (c7 hρ)

end Exhaustion

section Vertical

variable {ρ : ℝ}

/-- The model's closure proposal: the ball kernel is returned exactly and the
state is transported by the phase `i`. -/
def proposal : ClosureProposal (H → H → ℂ) H where
  kernel := kernel 2
  kernel_ne_zero := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [kernel] at this
  properlyCarries := fun _ s => s ≠ 0
  action := fun s => some (kernel 2, (Complex.I • (1 : H →L[ℂ] H)) s)

theorem I_norm : ‖Complex.I‖ = 1 := by simp

/-- C5's vertical line: the phase channel's orbit of the basepoint has
response the complex line through the basepoint. -/
theorem c5_vertical_line (hρ : ρ ≠ 0) :
    generatedResponse proposal (Complex.I • 1) I_norm (center 1 ρ) (center_ne_zero' hρ)
      (fun _ => rfl) (fun _ => rfl) (fun _ h => h) = Submodule.span ℂ {center 1 ρ} :=
  generatedResponse_eq_line _ _ _ _ _ _ _ _

/-- The basepoint is not horizontal at itself, so the vertical line meets
the horizontal subspace only in `0`. -/
theorem vertical_meets_horizontal (hρ : ρ ≠ 0) :
    Submodule.span ℂ {center 1 ρ} ⊓ horizontal (center 1 ρ) = ⊥ := by
  rw [eq_bot_iff]
  intro v ⟨hv, hh⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have h0 := (center_horizontal_iff 1 hρ _).mp hh
  have hr : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  simp [center] at h0
  rcases h0 with h | h
  · simp [h]
  · exact absurd h hρ

end Vertical

section CH3

/-- `CH³`: the horizontal subspace at the basepoint of `ℂ³` has dimension
two, so no single line is the admitted horizontal response. Every other
clause proved above has its analogue there; C7 is what fails. -/
theorem ch3_fails_c7 {ρ : ℝ} (hρ : ρ ≠ 0) {u : Chart 2} (hu : u ≠ 0) :
    horizontal (center 2 ρ) ≠ Submodule.span ℂ {u} :=
  no_single_channel_of_finrank_ge_two (by rw [horizontal_center_finrank hρ]) hu

end CH3
section C4

/-- The chart kernel `(1 − ⟨w,z⟩)⁻³` is the `ℂ × ℂ` ball kernel under the coordinate
identification `z ↦ (z 0, z 1)`. -/
theorem kernel_eq_ball_kernel (z w : Chart 1) :
    kernel 2 z w = BallReproduction.kernel (z 0, z 1) (w 0, w 1) := by
  unfold KernelBoundaryResponse.kernel BallReproduction.kernel BallReproduction.pair
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply]
  ring

/-- A chart point of norm less than one lies in the `ℂ × ℂ` ball. -/
theorem mem_ball_of_norm_lt {z : Chart 1} (hz : ‖z‖ < 1) :
    (z 0, z 1) ∈ BallReproduction.ball := by
  rw [BallReproduction.mem_ball]
  have h := hz
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, one_pow, Fin.sum_univ_two] at h
  exact h

/-- **C4 on `CH²`.** The chart kernel reproduces itself under the raw volume of the
unit ball, with the Bergman constant `π²/2`. The integral is taken on `ℂ × ℂ`
through the coordinate identification. -/
theorem c4 {z w : Chart 1} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    (∫ ζ in BallReproduction.ball,
        BallReproduction.kernel (z 0, z 1) ζ * BallReproduction.kernel ζ (w 0, w 1)) =
      ((Real.pi ^ 2 / 2 : ℝ) : ℂ) * kernel 2 z w := by
  rw [kernel_eq_ball_kernel]
  exact BallReproduction.reproduction (mem_ball_of_norm_lt hz) (mem_ball_of_norm_lt hw)

end C4

section Balanced

/-!
The balanced (traceless) representative of the transport on `CH²`:
`diag(iκ, −iκ)`. It moves the basepoint exactly as the common phase
`iκ·1` does, squares to `−κ²`, preserves the kernel along its flow, and has
the Euler half-return, but it conjugates the phase on the horizontal line
and has trace `0`, whereas the common phase has trace `2iκ`. The datum as
formalized does not choose between the two; the vertical orbit is the same.
-/

variable {ρ : ℝ}

/-- The balanced generator `diag(iκ, −iκ)` on the chart. -/
def balanced (κ : ℝ) : H →ₗ[ℂ] H where
  toFun v := WithLp.toLp 2 (fun i => (if i = 0 then (κ : ℂ) * Complex.I else -((κ : ℂ) * Complex.I)) * v i)
  map_add' v w := by
    ext i
    simp [mul_add]
  map_smul' c v := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

theorem balanced_apply (κ : ℝ) (v : H) :
    balanced κ v 0 = ((κ : ℂ) * Complex.I) * v 0 ∧
      balanced κ v 1 = -((κ : ℂ) * Complex.I) * v 1 := by
  constructor <;> simp [balanced]

/-- On the basepoint the balanced generator agrees with the common phase. -/
theorem balanced_center (κ : ℝ) (ρ : ℝ) :
    balanced κ (center 1 ρ) = geometricGenerator κ (center 1 ρ) := by
  ext i
  fin_cases i
  · simpa [geometricGenerator] using (balanced_apply κ (center 1 ρ)).1
  · simpa [geometricGenerator, center] using (balanced_apply κ (center 1 ρ)).2

/-- On the horizontal line the balanced generator is the conjugate phase. -/
theorem balanced_horizontal (κ : ℝ) (hρ : ρ ≠ 0) (w : H) (hw : w ∈ horizontal (center 1 ρ)) :
    balanced κ w = (-((κ : ℂ) * Complex.I)) • w := by
  have hw0 := (center_horizontal_iff 1 hρ w).mp hw
  ext i
  fin_cases i
  · simpa [hw0] using (balanced_apply κ w).1
  · simpa using (balanced_apply κ w).2

/-- The balanced generator squares to `−κ²`: the same Euler algebra. -/
theorem balanced_square (κ : ℝ) :
    balanced κ ∘ₗ balanced κ = (-((κ : ℂ) ^ 2)) • (LinearMap.id : H →ₗ[ℂ] H) := by
  ext v i
  fin_cases i
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, PiLp.smul_apply,
      smul_eq_mul]
    show balanced κ (balanced κ v) 0 = _
    rw [(balanced_apply κ _).1, (balanced_apply κ v).1]
    ring_nf
    simp [Complex.I_sq]
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, PiLp.smul_apply,
      smul_eq_mul]
    show balanced κ (balanced κ v) 1 = _
    rw [(balanced_apply κ _).2, (balanced_apply κ v).2]
    ring_nf
    simp [Complex.I_sq]

/-- The basepoint line and the horizontal subspace are complementary. -/
theorem isCompl_vertical_horizontal (hρ : ρ ≠ 0) :
    IsCompl (Submodule.span ℂ {center 1 ρ}) (horizontal (center 1 ρ)) := by
  refine IsCompl.of_eq (vertical_meets_horizontal hρ) ?_
  rw [eq_top_iff]
  intro v _
  have hr : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  refine Submodule.mem_sup.mpr ⟨(v 0 / ρ) • center 1 ρ, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩,
    v - (v 0 / ρ) • center 1 ρ, ?_, by abel⟩
  rw [center_horizontal_iff 1 hρ]
  simp [center, hr]

/-- The eigen-split of the balanced generator: `iκ` vertical, `−iκ` horizontal. -/
theorem balanced_split (κ : ℝ) (hρ : ρ ≠ 0) :
    BalancedTransport.Split (balanced κ) (center 1 ρ) (horizontal (center 1 ρ))
      ((κ : ℂ) * Complex.I) (-((κ : ℂ) * Complex.I)) where
  p_ne := center_ne_zero' hρ
  compl := isCompl_vertical_horizontal hρ
  vert := by rw [balanced_center]; rfl
  horiz := balanced_horizontal κ hρ

/-- The balanced generator is traceless: `iκ + (−iκ) = 0`. -/
theorem balanced_trace (κ : ℝ) (hρ : ρ ≠ 0) : LinearMap.trace ℂ H (balanced κ) = 0 := by
  have h := (balanced_split κ hρ).trace_add
  rw [dimension hρ] at h
  push_cast at h
  linear_combination h

/-- The common phase is not traceless: its trace is `2iκ`. -/
theorem geometricGenerator_trace (κ : ℝ) (hρ : ρ ≠ 0) :
    LinearMap.trace ℂ H ((geometricGenerator (H := H) κ : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      2 * ((κ : ℂ) * Complex.I) := by
  have : ((geometricGenerator (H := H) κ : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      ((κ : ℂ) * Complex.I) • LinearMap.id := by
    ext v i
    rfl
  rw [this, map_smul, LinearMap.trace_id, dimension hρ]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- The balanced selection theorem, instantiated: consistent on the model. -/
theorem balanced_dimension (hρ : ρ ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) : Module.finrank ℂ H = 2 :=
  (balanced_split κ hρ).finrank_eq_two_of_quadratic (ω := (κ : ℂ))
    (by exact_mod_cast hκ) (balanced_square κ) (balanced_trace κ hρ)

/-- The balanced flow `diag(e^{iκt}, e^{−iκt})`, written on the coordinate lines. -/
def balancedFlow (κ t : ℝ) (v : H) : H :=
  Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • (PiLp.single 2 0 (v 0) : H) +
    Complex.exp (-(((κ * t : ℝ) : ℂ) * Complex.I)) • (PiLp.single 2 1 (v 1) : H)

theorem balancedFlow_apply (κ t : ℝ) (v : H) :
    balancedFlow κ t v 0 = Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) * v 0 ∧
      balancedFlow κ t v 1 = Complex.exp (-(((κ * t : ℝ) : ℂ) * Complex.I)) * v 1 := by
  constructor <;> simp [balancedFlow]

/-- The balanced flow is the common phase followed by the isotropy element
`diag(1, e^{−2iκt})`, so it preserves the kernel (C2). -/
theorem balancedFlow_eq (κ t : ℝ) (v : H) :
    balancedFlow κ t v =
      geometricFlow κ t (diagIso (Complex.exp (-(2 * ((κ * t : ℝ) : ℂ) * Complex.I)))
        (by rw [show -(2 * ((κ * t : ℝ) : ℂ) * Complex.I) = ((-(2 * (κ * t)) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I]) v) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, geometricFlow, PiLp.smul_apply, smul_eq_mul]
    rw [(balancedFlow_apply κ t v).1, (diagIso_apply _ _ v).1]
  · simp only [Fin.mk_one, geometricFlow, PiLp.smul_apply, smul_eq_mul]
    rw [(balancedFlow_apply κ t v).2, (diagIso_apply _ _ v).2, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring

theorem c2_balanced (κ t : ℝ) (z w : H) :
    kernel 2 (balancedFlow κ t z) (balancedFlow κ t w) = kernel 2 z w := by
  rw [balancedFlow_eq, balancedFlow_eq, c2_phase, c2_isometry]

/-- The balanced flow moves the basepoint exactly as the common phase does:
the vertical orbit is the same line. -/
theorem balancedFlow_center (κ t : ℝ) (ρ : ℝ) :
    balancedFlow κ t (center 1 ρ) = geometricFlow κ t (center 1 ρ) := by
  ext i
  fin_cases i
  · simpa [geometricFlow] using (balancedFlow_apply κ t (center 1 ρ)).1
  · simpa [geometricFlow, center] using (balancedFlow_apply κ t (center 1 ρ)).2

/-- Euler on the balanced flow: the half-return is `−1` on the whole chart. -/
theorem balanced_half_return {κ : ℝ} (hκ : κ ≠ 0) (v : H) :
    balancedFlow κ (Real.pi / κ) v = -v := by
  have hπ : ((κ * (Real.pi / κ) : ℝ) : ℂ) = Real.pi := by
    rw [mul_div_cancel₀ _ hκ]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.neg_apply]
    rw [(balancedFlow_apply κ _ v).1, hπ, Complex.exp_pi_mul_I]
    ring
  · simp only [Fin.mk_one, PiLp.neg_apply]
    rw [(balancedFlow_apply κ _ v).2, hπ, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp

/-- The balanced flow has the balanced generator as its derivative at `t = 0`. -/
theorem balancedFlow_hasDerivAt_zero (κ : ℝ) (v : H) :
    HasDerivAt (fun t => balancedFlow κ t v) (balanced κ v) 0 := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt
  have h1 := ((h.const_mul (κ : ℂ)).mul_const Complex.I).cexp.smul_const
    (PiLp.single 2 0 (v 0) : H)
  have h2 := ((h.const_mul (κ : ℂ)).mul_const Complex.I).neg.cexp.smul_const
    (PiLp.single 2 1 (v 1) : H)
  have h12 := h1.add h2
  simp only [mul_one] at h12
  convert h12 using 1
  · funext t
    simp [balancedFlow, Complex.ofReal_mul]
  · ext i
    fin_cases i
    · simpa using (balanced_apply κ v).1
    · simpa using (balanced_apply κ v).2

end Balanced

section Frame

/-!
Frame reconstruction in `ℂ²` (a reviewer's route, September 25). A unit
direction `ν` has a horizontal line `ν^⊥`; a unit vector in it is fixed
only up to a phase. Fixing the determinant `det[ν, m] = δ` fixes the phase:
`m = δ(−ν̄₂, ν̄₁)`, the quaternionic partner. Under the isotropy `U(2)` of
the datum no equivariant partner exists even in `ℂ²` (`no_invariant_partner`):
the datum yields the line, not a vector. The determinant is preserved by
the balanced flow and scaled by the common phase (`balancedFlow_det`,
`geometricFlow_det`), so "fixed determinant" is the unimodular reading once
more.
-/

/-- The `2 × 2` determinant of a pair of chart vectors. -/
def det2 (u v : H) : ℂ := u 0 * v 1 - u 1 * v 0

/-- The partner `δ(−ν̄₂, ν̄₁)` of a direction `ν` with prescribed determinant `δ`. -/
def partner (δ : ℂ) (ν : H) : H :=
  (-(δ * starRingEnd ℂ (ν 1))) • (PiLp.single 2 0 1 : H) +
    (δ * starRingEnd ℂ (ν 0)) • (PiLp.single 2 1 1 : H)

theorem partner_apply (δ : ℂ) (ν : H) :
    partner δ ν 0 = -(δ * starRingEnd ℂ (ν 1)) ∧ partner δ ν 1 = δ * starRingEnd ℂ (ν 0) := by
  constructor <;> simp [partner]

/-- The unit-norm identity `ν₀ ν̄₀ + ν₁ ν̄₁ = 1`. -/
theorem unit_sum {ν : H} (hν : ‖ν‖ = 1) :
    ν 0 * starRingEnd ℂ (ν 0) + ν 1 * starRingEnd ℂ (ν 1) = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at hν
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_add, hν]
  simp

/-- The partner is horizontal to `ν`. -/
theorem partner_horizontal (δ : ℂ) (ν : H) : partner δ ν ∈ horizontal ν := by
  rw [mem_horizontal, PiLp.inner_apply, Fin.sum_univ_two, (partner_apply δ ν).1,
    (partner_apply δ ν).2]
  simp only [RCLike.inner_apply]
  ring

/-- The partner has the prescribed determinant. -/
theorem det2_partner {ν : H} (hν : ‖ν‖ = 1) (δ : ℂ) : det2 ν (partner δ ν) = δ := by
  unfold det2
  rw [(partner_apply δ ν).1, (partner_apply δ ν).2]
  linear_combination δ * unit_sum hν

/-- The partner is a unit vector. -/
theorem partner_norm {ν : H} (hν : ‖ν‖ = 1) {δ : ℂ} (hδ : ‖δ‖ = 1) : ‖partner δ ν‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two, (partner_apply δ ν).1,
    (partner_apply δ ν).2, norm_neg, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
    hδ, one_mul, one_mul, add_comm]
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at hν
  exact hν

/-- **Reconstruction.** A horizontal vector with the prescribed determinant is the partner. -/
theorem partner_unique {ν : H} (hν : ‖ν‖ = 1) {δ : ℂ} {m : H} (hm : m ∈ horizontal ν)
    (hdet : det2 ν m = δ) : m = partner δ ν := by
  have h1 : m 0 * starRingEnd ℂ (ν 0) + m 1 * starRingEnd ℂ (ν 1) = 0 := by
    rw [mem_horizontal, PiLp.inner_apply, Fin.sum_univ_two] at hm
    simpa only [RCLike.inner_apply] using hm
  have h2 : ν 0 * m 1 - ν 1 * m 0 = δ := hdet
  have hn := unit_sum hν
  ext i
  fin_cases i
  · show m 0 = partner δ ν 0
    rw [(partner_apply δ ν).1]
    linear_combination (-(m 0)) * hn + ν 0 * h1 - starRingEnd ℂ (ν 1) * h2
  · show m 1 = partner δ ν 1
    rw [(partner_apply δ ν).2]
    linear_combination (-(m 1)) * hn + ν 1 * h1 + starRingEnd ℂ (ν 0) * h2

/-- Under the isotropy `U(2)` of the basepoint, a horizontal vector fixed by every
`diag(1, c)` vanishes: the datum selects the horizontal line, not a partner. -/
theorem no_invariant_partner {ρ : ℝ} (hρ : ρ ≠ 0) {m : H} (hm : m ∈ horizontal (center 1 ρ))
    (hinv : ∀ (c : ℂ) (hc : ‖c‖ = 1), diagIso c hc m = m) : m = 0 := by
  have h0 := (center_horizontal_iff 1 hρ m).mp hm
  have hneg : ‖(-1 : ℂ)‖ = 1 := by simp
  have h1 := congrArg (fun v : H => v 1) (hinv (-1) hneg)
  simp only at h1
  rw [(diagIso_apply (-1) hneg m).2] at h1
  have hm1 : m 1 = 0 := by linear_combination -h1 / 2
  ext i
  fin_cases i
  · simpa using h0
  · simpa using hm1

/-- The isotropy element `diag(1, c)` has frame determinant `c`, so the fixed
determinant `1` leaves only the identity. -/
theorem diagIso_det2 (c : ℂ) (hc : ‖c‖ = 1) (u v : H) :
    det2 (diagIso c hc u) (diagIso c hc v) = c * det2 u v := by
  unfold det2
  rw [(diagIso_apply c hc u).1, (diagIso_apply c hc u).2, (diagIso_apply c hc v).1,
    (diagIso_apply c hc v).2]
  ring

/-- The balanced flow preserves the frame determinant. -/
theorem balancedFlow_det (κ t : ℝ) (u v : H) :
    det2 (balancedFlow κ t u) (balancedFlow κ t v) = det2 u v := by
  unfold det2
  rw [(balancedFlow_apply κ t u).1, (balancedFlow_apply κ t u).2, (balancedFlow_apply κ t v).1,
    (balancedFlow_apply κ t v).2]
  have h : Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(((κ * t : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (u 0 * v 1 - u 1 * v 0) * h

/-- The common phase scales the frame determinant by `e^{2iκt}`: it is not unimodular. -/
theorem geometricFlow_det (κ t : ℝ) (u v : H) :
    det2 (geometricFlow κ t u) (geometricFlow κ t v) =
      Complex.exp (2 * (((κ * t : ℝ) : ℂ) * Complex.I)) * det2 u v := by
  unfold det2 geometricFlow
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show (2 : ℂ) * (((κ * t : ℝ) : ℂ) * Complex.I) =
    ((κ * t : ℝ) : ℂ) * Complex.I + ((κ * t : ℝ) : ℂ) * Complex.I by ring, Complex.exp_add]
  ring

end Frame

end Drk.FPL.CH2Model
