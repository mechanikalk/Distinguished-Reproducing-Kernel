-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Field

/-!
Radial checks for the trial ball family, with complex dimension n+1.
These are actual one-dimensional integral/derivative results, not a
formalization of the full several-variable Bergman reproduction theorem.
-/

noncomputable section

namespace Drk.FPL.BallNormalization

open MeasureTheory Filter Set

/-- Probability Euclidean ball volume has squared-radius density d * t^(d-1).
The reduction from ball volume to this radial density is not formalized here. -/
-- Review role: DIAGNOSTIC | BallNormalization.normalized_radial_mass
theorem normalized_radial_mass (n : ℕ) :
    (∫ t : ℝ in 0..1, ((n : ℝ) + 1) * t ^ n) = 1 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [hn]

-- Review role: DIAGNOSTIC | BallNormalization.cutoffPrimitive
def cutoffPrimitive (n : ℕ) (t : ℝ) : ℝ :=
  (t / (1 - t)) ^ (n + 1) / ((n : ℝ) + 1)

/-- The unweighted hyperbolic-volume radial integrand has an elementary primitive. -/
-- Review role: DIAGNOSTIC | BallNormalization.cutoffPrimitive_hasDerivAt
theorem cutoffPrimitive_hasDerivAt (n : ℕ) {t : ℝ} (ht : t ≠ 1) :
    HasDerivAt (cutoffPrimitive n) (t ^ n / (1 - t) ^ (n + 2)) t := by
  have hden : (1 : ℝ) - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hfrac : HasDerivAt (fun x : ℝ => x / (1 - x)) (1 / (1 - t) ^ 2) t := by
    convert (hasDerivAt_id t).div ((hasDerivAt_id t).const_sub 1) hden using 1
    dsimp
    ring
  have h := (hfrac.pow (n + 1)).div_const ((n : ℝ) + 1)
  convert h using 1
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_pow, pow_add]
  field_simp

-- Review role: DIAGNOSTIC | BallNormalization.cutoffPrimitive_at_zero
theorem cutoffPrimitive_at_zero (n : ℕ) : cutoffPrimitive n 0 = 0 := by
  simp [cutoffPrimitive]

/-- A parameter approaching the boundary turns the primitive into a growing power. -/
-- Review role: DIAGNOSTIC | BallNormalization.cutoffPrimitive_at_ratio
theorem cutoffPrimitive_at_ratio (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    cutoffPrimitive n (R / (1 + R)) = R ^ (n + 1) / ((n : ℝ) + 1) := by
  have hden : (1 : ℝ) + R ≠ 0 := by positivity
  unfold cutoffPrimitive
  congr 2
  field_simp
  ring

/-- Exact radial cutoff integral; the full ball polar-coordinate reduction is separate. -/
-- Review role: DIAGNOSTIC | BallNormalization.raw_radial_cutoff
theorem raw_radial_cutoff (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    (∫ t : ℝ in 0..a, t ^ n / (1 - t) ^ (n + 2)) = cutoffPrimitive n a := by
  have hne : ∀ x ∈ uIcc 0 a, (1 : ℝ) - x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le ha] at hx
    exact ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hx.2 ha1))
  have hcont : ContinuousOn (fun t : ℝ => t ^ n / (1 - t) ^ (n + 2)) (uIcc 0 a) :=
    (continuous_id.pow n).continuousOn.div
      ((continuous_const.sub continuous_id).pow (n + 2)).continuousOn
      (fun x hx => pow_ne_zero _ (hne x hx))
  have hderiv : ∀ x ∈ uIcc 0 a,
      HasDerivAt (cutoffPrimitive n) (x ^ n / (1 - x) ^ (n + 2)) x := by
    intro x hx
    apply cutoffPrimitive_hasDerivAt
    intro heq
    exact hne x hx (by rw [heq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    cutoffPrimitive_at_zero, sub_zero]

/-- Cutoffs approaching the boundary have mass tending to infinity in every dimension. -/
-- Review role: DIAGNOSTIC | BallNormalization.raw_radial_cutoff_tendsto_atTop
theorem raw_radial_cutoff_tendsto_atTop (n : ℕ) :
    Tendsto (fun R : ℝ => ∫ t : ℝ in 0..(R / (1 + R)),
      t ^ n / (1 - t) ^ (n + 2)) atTop atTop := by
  have hpow : Tendsto (fun R : ℝ => R ^ (n + 1) / ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_pow_atTop (Nat.succ_ne_zero n)).atTop_div_const (by positivity)
  apply hpow.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hpos : (0 : ℝ) < 1 + R := by positivity
  rw [raw_radial_cutoff n (div_nonneg hR hpos.le)
    ((div_lt_one hpos).mpr (by linarith)), cutoffPrimitive_at_ratio n hR]

end Drk.FPL.BallNormalization
