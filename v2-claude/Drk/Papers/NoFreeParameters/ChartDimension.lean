import Drk.Papers.NoFreeParameters.ClosedHistory
import Drk.Papers.NoFreeParameters.KernelBoundaryResponse

/-!
The count is a computation, not an input.

For the ball kernel on `ℂ^(m+1)` the horizontal subspace at a centered
point is the orthogonal complement of that point, so its complex dimension
is `m`. That is the paper's `dim_ℂ E_∂ = n − 1` with `n = m + 1`, computed
from the kernel formula rather than supplied. Combined with C7 on the
produced line (a field of `ClosedHistory`), `n = 2` follows with no count
hypothesis. What remains is the identification of the admitted response
with the candidate's horizontal subspace, which is the statement that the
candidate belongs to the ball-kernel class.
-/

noncomputable section
namespace Drk.FPL.ChartDimension

open Drk.DRK KernelBoundaryResponse
open scoped InnerProductSpace

section Horizontal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The kernel's horizontal subspace is the orthogonal complement of the point. -/
theorem horizontal_eq_orthogonal (z : H) :
    horizontal z = (ℂ ∙ z)ᗮ := by
  ext v
  rw [mem_horizontal, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- The horizontal dimension is one less than the ambient dimension. -/
theorem horizontal_finrank {n : ℕ} [Fact (Module.finrank ℂ H = n + 1)] {z : H} (hz : z ≠ 0) :
    Module.finrank ℂ (horizontal z) = n := by
  rw [horizontal_eq_orthogonal]
  exact Submodule.finrank_orthogonal_span_singleton hz

end Horizontal

section Jet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The horizontal subspace of ANY kernel at a point: the kernel of its
first-order response functional there. No ball is involved. -/
def jetHorizontal (r : H →L[ℂ] ℂ) : Submodule ℂ H := LinearMap.ker r.toLinearMap

/-- Codimension one whenever the first-order response is nonzero (C5). This
is the count `n − 1` for every kernel, not only the ball's. -/
theorem jetHorizontal_finrank [FiniteDimensional ℂ H] {r : H →L[ℂ] ℂ} (hr : r ≠ 0) :
    Module.finrank ℂ (jetHorizontal r) = Module.finrank ℂ H - 1 := by
  have hrank := LinearMap.finrank_range_add_finrank_ker r.toLinearMap
  have hne : LinearMap.range r.toLinearMap ≠ ⊥ := by
    rw [Ne, LinearMap.range_eq_bot]
    intro h
    apply hr
    ext v
    exact congrArg (fun f : H →ₗ[ℂ] ℂ => f v) h
  have h1 : Module.finrank ℂ (LinearMap.range r.toLinearMap) ≤ 1 :=
    (Submodule.finrank_le _).trans (by simp)
  have h0 : Module.finrank ℂ (LinearMap.range r.toLinearMap) ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero]
    exact hne
  change Module.finrank ℂ (LinearMap.ker r.toLinearMap) = _
  omega

/-- The generated line is the jet-horizontal subspace iff the state space
has complex dimension two. No ball, no curvature, no classification. -/
theorem line_eq_jetHorizontal_iff [FiniteDimensional ℂ H] {r : H →L[ℂ] ℂ} (hr : r ≠ 0)
    {u : H} (hu : u ≠ 0) (hmem : u ∈ jetHorizontal r) :
    Submodule.span ℂ {u} = jetHorizontal r ↔ Module.finrank ℂ H = 2 := by
  constructor
  · intro h
    have h1 := jetHorizontal_finrank hr
    rw [← h, finrank_span_singleton hu] at h1
    have hpos : 0 < Module.finrank ℂ H := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨u, hu⟩
    omega
  · intro h
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem u _).mpr hmem
    · rw [finrank_span_singleton hu, jetHorizontal_finrank hr, h]

/-- The ball chart's horizontal subspace is the jet-horizontal subspace of
its kernel's first-order response, which is the pairing with the point. -/
theorem horizontal_eq_jetHorizontal (z : H) :
    horizontal z = jetHorizontal (innerSL ℂ z) := rfl

end Jet

section Chart

variable {m : ℕ}

theorem chart_finrank (m : ℕ) : Module.finrank ℂ (Chart m) = m + 1 := by
  simp [Chart]

theorem center_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0) : center m ρ ≠ 0 := by
  intro h
  have := congrArg (fun v : Chart m => v 0) h
  simp [center, hρ] at this

/-- The paper's count `n − 1`, computed: `dim_ℂ E_∂ = (m + 1) − 1 = m`. -/
theorem horizontal_center_finrank {ρ : ℝ} (hρ : ρ ≠ 0) :
    Module.finrank ℂ (horizontal (center m ρ)) = m := by
  haveI : Fact (Module.finrank ℂ (Chart m) = m + 1) := ⟨chart_finrank m⟩
  exact horizontal_finrank (center_ne_zero hρ)

/-- C7 on the ball chart holds exactly in complex dimension two. -/
theorem horizontal_eq_line_iff {ρ : ℝ} (hρ : ρ ≠ 0) {u : Chart m}
    (hu : u ≠ 0) (hmem : u ∈ horizontal (center m ρ)) :
    horizontal (center m ρ) = Submodule.span ℂ {u} ↔ m + 1 = 2 := by
  constructor
  · intro h
    have h1 := horizontal_center_finrank (m := m) hρ
    rw [h, finrank_span_singleton hu] at h1
    omega
  · intro h
    have hm : m = 1 := by omega
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem u _).mpr hmem
    · rw [finrank_span_singleton hu, horizontal_center_finrank hρ, hm]

variable {X : Type*} [RKHS ℂ (Chart m) X ℂ]

/-- A closed history whose admitted response is the ball chart's horizontal
subspace lives in complex dimension two. The count is computed, not assumed. -/
theorem ClosedHistory.chart_dimension (C : ClosedHistory X (Chart m)) {ρ : ℝ}
    (hρ : ρ ≠ 0) (hadm : C.admitted = horizontal (center m ρ)) : m + 1 = 2 := by
  have h := C.admitted_finrank
  rw [hadm, horizontal_center_finrank hρ] at h
  omega

/-- Conversely, in any other dimension no closed history can have the ball
chart's horizontal subspace as its admitted response. -/
theorem no_closedHistory_of_ne_two (C : ClosedHistory X (Chart m)) {ρ : ℝ}
    (hρ : ρ ≠ 0) (hne : m + 1 ≠ 2) : C.admitted ≠ horizontal (center m ρ) :=
  fun h => hne (ClosedHistory.chart_dimension C hρ h)

end Chart
end Drk.FPL.ChartDimension
