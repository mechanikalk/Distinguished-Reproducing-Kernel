import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Tactic.Choose

/-!
# Normalizing a complex projective orbit

A linear lift T of the unit shift returns to the starting representative
after n steps up to a nonzero scalar. Rescale T once by a complex n-th
root of its inverse. The resulting lift A closes exactly at the initial
vector. A second map B acting by doubling the index still acts up to a
nonzero scalar, which is allowed to vary with the index.
-/

namespace CompactDualSpectrum.Plane

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A projectively implemented shift stays proportional to each chosen representative. -/
theorem orbit_proportional (v : ℕ → V) (T : Module.End ℂ V)
    (hT : ∀ i : ℕ, ∃ t : ℂ, t ≠ 0 ∧ T (v i) = t • v (i+1))
    (i : ℕ) : ∃ t : ℂ, t ≠ 0 ∧ (T^i) (v 0) = t • v i := by
  induction i with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ i hi =>
    obtain ⟨a, ha, hea⟩ := hi
    obtain ⟨c, hc, hec⟩ := hT i
    exact ⟨a*c, mul_ne_zero ha hc, by
      rw [pow_succ', Module.End.mul_apply, hea, map_smul, hec, smul_smul]⟩

/-- Normalize an n-step projective orbit without requiring a global relation
between the two linear maps away from the chosen representatives. -/
theorem normalize_orbit {n : ℕ} (hn : 0 < n) (v : ℕ → V) (hv : v n = v 0)
    (T B : Module.End ℂ V)
    (hT : ∀ i : ℕ, ∃ t : ℂ, t ≠ 0 ∧ T (v i) = t • v (i+1))
    (hB : ∀ i : ℕ, ∃ t : ℂ, t ≠ 0 ∧ B (v i) = t • v (2*i)) :
    ∃ (A : Module.End ℂ V) (b : ℕ → ℂ), (A^n) (v 0) = v 0 ∧
      (∃ c : ℂ, c ≠ 0 ∧ A (v 0) = c • v 1) ∧
      (∀ i, b i ≠ 0) ∧ ∀ i, B ((A^i) (v 0)) = b i • (A^(2*i)) (v 0) := by
  obtain ⟨t, ht, het⟩ := orbit_proportional v T hT n
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq t⁻¹ hn
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz, zero_pow hn.ne'] at hu
    exact inv_ne_zero ht hu.symm
  let A := u • T
  have hclose : (A^n) (v 0) = v 0 := by
    unfold A
    rw [smul_pow, LinearMap.smul_apply, hu, het, hv, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hA (i : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ A (v i) = c • v (i+1) := by
    obtain ⟨a, ha, he⟩ := hT i
    exact ⟨u*a, mul_ne_zero hu0 ha, by unfold A; rw [LinearMap.smul_apply, he, smul_smul]⟩
  have hscale (i : ℕ) :
      ∃ w : ℂ, w ≠ 0 ∧ B ((A^i) (v 0)) = w • (A^(2*i)) (v 0) := by
    obtain ⟨a, ha, hea⟩ := orbit_proportional v A hA i
    obtain ⟨c, hc, hec⟩ := orbit_proportional v A hA (2*i)
    obtain ⟨d, hd, hed⟩ := hB i
    refine ⟨a*d/c, div_ne_zero (mul_ne_zero ha hd) hc, ?_⟩
    rw [hea, hec, map_smul, hed, smul_smul, smul_smul, div_mul_cancel₀ _ hc]
  choose b hb he using hscale
  exact ⟨A, b, hclose, hA 0, hb, he⟩

#print axioms orbit_proportional
#print axioms normalize_orbit

end CompactDualSpectrum.Plane
