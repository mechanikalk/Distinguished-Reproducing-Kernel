import Mathlib.Algebra.Group.Conj
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
Exact transport identities for a return expressed in changing frames. The
event from frame `gNow` to frame `gNext` is `gNext * R * gNow⁻¹`. Intermediate
frames cancel in the chronological product. In particular, a closed frame
path retains the order-four return exactly.

These identities apply to any group representation, including a specified
unitary realization. They do not select a boost path, impose a matching
condition on the datum, or identify arithmetic zeros with a spectrum.
-/
namespace HilbertPolya.CoupledReturnTransport

section Group
variable {G : Type*} [Group G]

/-- One return, with distinct source and destination frames. -/
def event (gNext gNow R : G) : G := gNext * R * gNow⁻¹

/-- The transported event intertwines the two frames exactly. -/
theorem event_intertwines (gNext gNow R : G) :
    event gNext gNow R * gNow = gNext * R := by
  simp [event, mul_assoc]

/-- Consecutive events cancel their shared frame, without commutativity. -/
theorem event_compose (g₂ g₁ g₀ R₂ R₁ : G) :
    event g₂ g₁ R₂ * event g₁ g₀ R₁ = event g₂ g₀ (R₂ * R₁) := by
  simp [event, mul_assoc]

/-- Chronological product: the latest event acts on the left. -/
def pathReturn (g : ℕ → G) (R : G) : ℕ → G
  | 0 => 1
  | n + 1 => event (g (n+1)) (g n) R * pathReturn g R n

/-- All intermediate frame dependence cancels at every finite length. -/
theorem pathReturn_telescopes (g : ℕ → G) (R : G) (n : ℕ) :
    pathReturn g R n = g n * R^n * (g 0)⁻¹ := by
  induction n with
  | zero => simp [pathReturn]
  | succ n ih => simp [pathReturn, ih, event, pow_succ', mul_assoc]

/-- A closed frame path conjugates the original accumulated return. -/
theorem closed_path_return (g : ℕ → G) (R : G) (n : ℕ)
    (hg : g n = g 0) :
    pathReturn g R n = g 0 * R^n * (g 0)⁻¹ := by
  rw [pathReturn_telescopes, hg]

/-- Repeated returns in a single fixed frame are conjugate powers. -/
theorem same_frame_power (g R : G) (n : ℕ) :
    (event g g R)^n = g * R^n * g⁻¹ := by
  exact conj_pow

/-- Explicit four-event identity, retaining all four events. -/
theorem four_events_telescope (g₄ g₃ g₂ g₁ g₀ R : G) :
    event g₄ g₃ R * event g₃ g₂ R * event g₂ g₁ R * event g₁ g₀ R =
      g₄ * R^4 * g₀⁻¹ := by
  simp [event, pow_succ, mul_assoc]

/-- For an order-four return, only the endpoint frame mismatch remains. -/
theorem four_cycle_frame_mismatch (g₄ g₃ g₂ g₁ g₀ R : G)
    (hR : R^4 = 1) :
    event g₄ g₃ R * event g₃ g₂ R * event g₂ g₁ R * event g₁ g₀ R =
      g₄ * g₀⁻¹ := by
  rw [four_events_telescope, hR, mul_one]

/-- A closed frame loop preserves the full order-four reproduction. -/
theorem closed_four_cycle (g₄ g₃ g₂ g₁ g₀ R : G)
    (hg : g₄ = g₀) (hR : R^4 = 1) :
    event g₄ g₃ R * event g₃ g₂ R * event g₂ g₁ R * event g₁ g₀ R = 1 := by
  rw [four_cycle_frame_mismatch g₄ g₃ g₂ g₁ g₀ R hR, hg, mul_inv_cancel]

/-- A specified boost transported with the axis after `j` returns. -/
def carriedAxis (r b : G) (j : ℕ) : G := r^j * b * (r^j)⁻¹

/-- Boost-then-return in the carried axis, distinct from a frame change of `r`. -/
theorem carried_step_eq_event (r b : G) (j : ℕ) :
    r * carriedAxis r b j = event (r^(j+1)) (r^j) b := by
  simp [carriedAxis, event, pow_succ', mul_assoc]

/-- Four equal carried-axis boosts accumulate as `b⁴`; they do not cancel. -/
theorem carried_axis_four_cycle (r b : G) :
    (r * carriedAxis r b 3) * (r * carriedAxis r b 2) *
      (r * carriedAxis r b 1) * (r * carriedAxis r b 0) = r^4 * b^4 := by
  simp_rw [carried_step_eq_event]
  rw [four_events_telescope]
  simp

/-- Closing the discrete return leaves the accumulated carried boost. -/
theorem closed_return_carried_axis_four_cycle (r b : G) (hr : r^4 = 1) :
    (r * carriedAxis r b 3) * (r * carriedAxis r b 2) *
      (r * carriedAxis r b 1) * (r * carriedAxis r b 0) = b^4 := by
  rw [carried_axis_four_cycle, hr, one_mul]

end Group

section Matrix
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

/-- The finite matching characteristic is invariant under a frame change. -/
theorem characteristic_frame_invariant (g : (Matrix ι ι K)ˣ)
    (A : Matrix ι ι K) (w : K) :
    (1 - w • (g.val * A * g⁻¹.val)).det = (1 - w • A).det := by
  have h : g.val * (1 - w • A) * g⁻¹.val =
      1 - w • (g.val * A * g⁻¹.val) := by
    simp [mul_sub, sub_mul]
  rw [← h]
  exact Matrix.det_units_conj g (1 - w • A)

end Matrix

end HilbertPolya.CoupledReturnTransport
