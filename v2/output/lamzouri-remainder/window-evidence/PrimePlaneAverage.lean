import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Data.Complex.Basic

/-!
# Finite Fourier sums of a periodic linear orbit

The sum is unnormalized. Only the initial vector needs to return after
`n` steps. Nothing is assumed about the action on the rest of the space.
-/

namespace CompactDualSpectrum.Plane

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable def avg (T : Module.End ℂ V) (n : ℕ) (u : ℂ) : Module.End ℂ V :=
  ∑ i ∈ Finset.range n, (u ^ i) • (T ^ i)

theorem avg_apply (T : Module.End ℂ V) (n : ℕ) (u : ℂ) (v : V) :
    avg T n u v = ∑ i ∈ Finset.range n, (u ^ i) • ((T ^ i) v) := by
  simp only [avg, LinearMap.sum_apply, LinearMap.smul_apply]

private theorem avg_commute (T : Module.End ℂ V) (n : ℕ) (u : ℂ) (v : V) :
    avg T n u (T v) = T (avg T n u v) := by
  rw [avg_apply, avg_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, ← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]

/-- A cyclic shift of the weighted sum contributes the inverse phase. -/
theorem avg_eigen (T : Module.End ℂ V) {n : ℕ} {u : ℂ} {v : V}
    (hn : 0 < n) (hu : u ^ n = 1) (hv : (T ^ n) v = v) :
    T (avg T n u v) = u⁻¹ • avg T n u v := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hu
    exact zero_ne_one hu
  let f : ℕ → V := fun i => (u ^ i) • ((T ^ i) v)
  have endpoint : f n = f 0 := by simp [f, hu, hv]
  apply (eq_inv_smul_iff₀ hu0).mpr
  rw [avg_apply, map_sum, Finset.smul_sum]
  calc
    _ = ∑ i ∈ Finset.range n, f (i + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [f, map_smul, smul_smul, pow_succ', Module.End.mul_apply]
    _ = ∑ i ∈ Finset.range n, f i := by
      apply add_right_cancel (b := f 0)
      rw [← Finset.sum_range_succ', Finset.sum_range_succ, endpoint]

theorem avg_shift (T : Module.End ℂ V) {n : ℕ} {u : ℂ} {v : V}
    (hn : 0 < n) (hu : u ^ n = 1) (hv : (T ^ n) v = v) (j : ℕ) :
    avg T n u ((T ^ j) v) = (u⁻¹) ^ j • avg T n u v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' T, Module.End.mul_apply, avg_commute, ih, map_smul,
      avg_eigen T hn hu hv, smul_smul, pow_succ]

#print axioms avg_apply
#print axioms avg_eigen
#print axioms avg_shift

end CompactDualSpectrum.Plane
