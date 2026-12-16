import Drk.Papers.NoFreeParameters.QuaternionicCubicPositivity
import Drk.Papers.NoFreeParameters.OctonionicCircleContraction

/-!
The literal compact cubic on the genuine real Fano octonion algebra fails
positivity already on its quaternionic subalgebra. The seven labels are the
origin and opposite half-axis points in Fano directions 0, 1, 3. Their real
Gram energy is exactly -9/4 with the same real coefficients as the quaternionic
test. Every point lies strictly inside the unit ball.

Multiplication and conjugation of the embedded quaternionic subalgebra are
calculated below. Octonionic powers have an explicit parenthesization; no
associative octonion group or algebra structure is introduced. The conclusion
excludes this literal full-coefficient cubic extension, not every possible
H/O reproductive candidate or every different scalar contraction.
-/

noncomputable section
namespace Drk.FPL.OctonionicCubicPositivity

open Quaternion OctonionicBoundaryObstruction OctonionicCircleContraction
open scoped BigOperators InnerProductSpace

/-- The previously constructed real four-plane is a genuine product subalgebra
of the Fano octonion multiplication, with i,j,k in directions 0,1,3. -/
-- Review role: BRIDGE | OctonionicCubicPositivity.quaternionSlice_product
theorem quaternionSlice_product (q r : Quaternion ℝ) :
    octMul (quaternionSlice q) (quaternionSlice r) = quaternionSlice (q * r) := by
  apply Prod.ext
  · simp [octMul, quaternionSlice, gram, Fin.sum_univ_succ]
    ring
  · funext i
    fin_cases i <;>
      simp [octMul, quaternionSlice, cross, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

-- Review role: BRIDGE | OctonionicCubicPositivity.quaternionSlice_conj
theorem quaternionSlice_conj (q : Quaternion ℝ) :
    octConj (quaternionSlice q) = quaternionSlice (star q) := by
  apply Prod.ext
  · simp [octConj, quaternionSlice]
  · funext i
    fin_cases i <;> simp [octConj, quaternionSlice]

/-- Explicit rightmost-factor recursion avoids assuming global associativity. -/
-- Review role: SUPPORT | OctonionicCubicPositivity.power
def power (x : Horizontal) : ℕ → Horizontal
  | 0 => (1, 0)
  | p + 1 => octMul (power x p) x

/-- The literal octonionic pointwise power, with the same order q conjugate(r). -/
-- Review role: SUPPORT | OctonionicCubicPositivity.powerKernel
def powerKernel (p : ℕ) (q r : Horizontal) : Horizontal :=
  power ((1, 0) + octMul q (octConj r)) p

-- Review role: BRIDGE | OctonionicCubicPositivity.power_quaternionSlice
theorem power_quaternionSlice (q : Quaternion ℝ) (p : ℕ) :
    power (quaternionSlice q) p = quaternionSlice (q ^ p) := by
  induction p with
  | zero =>
    simp [power, quaternionSlice]
    funext i
    fin_cases i <;> rfl
  | succ p hp =>
    rw [power, hp, quaternionSlice_product, pow_succ]

/-- The literal candidate agrees with the full quaternionic power on the
calculated subalgebra, without discarding any imaginary coordinates. -/
-- Review role: MAIN | OctonionicCubicPositivity.kernel_quaternionSlice
theorem kernel_quaternionSlice (p : ℕ) (q r : Quaternion ℝ) :
    powerKernel p (quaternionSlice q) (quaternionSlice r) =
      quaternionSlice (QuaternionicCubicPositivity.powerKernel p q r) := by
  unfold powerKernel
  rw [quaternionSlice_conj, quaternionSlice_product]
  have hone : (1, (0 : Vertical)) = quaternionSlice (1 : Quaternion ℝ) := by
    simp [quaternionSlice]
    funext i
    fin_cases i <;> rfl
  rw [hone, ← map_add, power_quaternionSlice]
  rfl

/-- The same seven points, now in the actual Fano octonion carrier. -/
-- Review role: SUPPORT | OctonionicCubicPositivity.probe
def probe (a : Fin 7) : Horizontal :=
  quaternionSlice (QuaternionicCubicPositivity.probe a)

-- Review role: SUPPORT | OctonionicCubicPositivity.energy
def energy (p : ℕ) : ℝ :=
  ∑ a, ∑ b, QuaternionicCubicPositivity.coefficient a *
    QuaternionicCubicPositivity.coefficient b * (powerKernel p (probe a) (probe b)).1

/-- Euclidean squared norm agrees exactly on the product subalgebra. -/
-- Review role: BRIDGE | OctonionicCubicPositivity.quaternionSlice_normSq
theorem quaternionSlice_normSq (q : Quaternion ℝ) :
    (quaternionSlice q).1 ^ 2 + gram (quaternionSlice q).2 (quaternionSlice q).2 =
      Quaternion.normSq q := by
  simp [quaternionSlice, gram, Quaternion.normSq_def', Fin.sum_univ_succ]
  ring

-- Review role: MAIN | OctonionicCubicPositivity.probes_inside
theorem probes_inside (a : Fin 7) : (probe a).1 ^ 2 + gram (probe a).2 (probe a).2 < 1 := by
  rw [probe, quaternionSlice_normSq]
  exact QuaternionicCubicPositivity.probes_inside a

-- Review role: BRIDGE | OctonionicCubicPositivity.energy_eq_quaternionic
theorem energy_eq_quaternionic (p : ℕ) : energy p = QuaternionicCubicPositivity.energy p := by
  unfold energy QuaternionicCubicPositivity.energy
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [probe, probe, kernel_quaternionSlice]
  rfl

/-- The linear case retains the original zero-energy relation. -/
-- Review role: MAIN | OctonionicCubicPositivity.linear_energy
theorem linear_energy : energy 1 = 0 := by
  rw [energy_eq_quaternionic, QuaternionicCubicPositivity.linear_energy]

/-- The cubic fails positivity on seven strictly interior labels. -/
-- Review role: MAIN | OctonionicCubicPositivity.cubic_energy
theorem cubic_energy : energy 3 = -(9 / 4 : ℝ) := by
  rw [energy_eq_quaternionic, QuaternionicCubicPositivity.cubic_energy]

/-- These literal cubic pairings cannot be the real Gram matrix of any Hilbert
space section family. This is already a necessary test for reproduction. -/
-- Review role: MAIN | OctonionicCubicPositivity.no_gram_realization
theorem no_gram_realization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : Fin 7 → E)
    (hgram : ∀ a b, ⟪v a, v b⟫_ℝ = (powerKernel 3 (probe a) (probe b)).1) : False := by
  apply QuaternionicCubicPositivity.no_gram_realization v
  intro a b
  rw [hgram, probe, probe, kernel_quaternionSlice]
  rfl

end Drk.FPL.OctonionicCubicPositivity
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
