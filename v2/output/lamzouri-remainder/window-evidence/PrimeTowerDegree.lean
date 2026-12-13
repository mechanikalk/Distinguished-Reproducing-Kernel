import PrimeEndomorphismP256
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Geometric degree growth for finite approximations of a cubic root

Write α = u + vπ in the P-256 Frobenius order. Reduction of
π² = tπ − p gives the two coefficients of α² + α + 1 below.
From level 9 onward every solution has trace −1 and norm 1 modulo
the full modulus. The norm is strictly larger than 1 as an integer.
The geometric application identifies the degree with this norm.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse

/-- Coordinate form of divisibility by 3^r in the integral basis (1, π). -/
def TowerCongruence (r : ℕ) (u v : ℤ) : Prop :=
  (3:ℤ)^r ∣ u^2 - (pR:ℤ)*v^2 + u + 1 ∧
  (3:ℤ)^r ∣ v*(2*u+t*v+1)

theorem tower_coefficients {K : Type*} [CommRing K] (π : K)
    (hπ : π^2 - (t:K)*π + (pR:K) = 0) (u v : ℤ) :
    let α := (u:K) + (v:K)*π
    α^2 + α + 1 = ((u^2 - (pR:ℤ)*v^2 + u + 1 : ℤ) : K) +
      ((v*(2*u+t*v+1) : ℤ) : K)*π := by
  dsimp only
  push_cast
  linear_combination (v:K)^2 * hπ

private theorem residue_nine :
    ∀ a b : ZMod 9, a^2 - 4*b^2 + a + 1 = 0 → 3*b ≠ 0 := by
  decide +kernel

/-- For a scalar modulo three the constant coefficient already obstructs
lifting to level nine. -/
theorem tower_unit_coefficient {r : ℕ} {u v : ℤ} (hr : 2 ≤ r)
    (h : TowerCongruence r u v) : ¬ (3:ℤ) ∣ v := by
  have hd : (9:ℤ) ∣ (3:ℤ)^r := pow_dvd_pow (3:ℤ) hr
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr (hd.trans h.1)
  push_cast at he
  rw [show (pR : ZMod 9) = 4 by decide +kernel] at he
  intro hv
  apply residue_nine _ _ he
  have hz : (9:ℤ) ∣ 3*v := by
    obtain ⟨w,rfl⟩ := hv
    exact ⟨w, by ring⟩
  simpa only [Int.cast_mul, Int.cast_ofNat] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr hz

theorem tower_trace_norm {r : ℕ} {u v : ℤ} (hr : 2 ≤ r)
    (h : TowerCongruence r u v) :
    (3:ℤ)^r ∣ 2*u+t*v+1 ∧ (3:ℤ)^r ∣ frobeniusNorm u v - 1 := by
  have hp : Prime (3:ℤ) := by norm_num
  have hc : IsCoprime (3:ℤ) v :=
    hp.coprime_iff_not_dvd.mpr (tower_unit_coefficient hr h)
  have ht : (3:ℤ)^r ∣ 2*u+t*v+1 := (hc.pow_left).dvd_of_dvd_mul_left h.2
  refine ⟨ht, ?_⟩
  rw [show frobeniusNorm u v - 1 =
      u*(2*u+t*v+1) - (u^2 - (pR:ℤ)*v^2 + u + 1) by unfold frobeniusNorm; ring]
  exact dvd_sub (dvd_mul_of_dvd_right ht u) h.1

/-- The norm must lie in a positive nonzero progression above 1. -/
theorem tower_degree_strong {r : ℕ} {u v : ℤ} (hr : 2 ≤ r)
    (h : TowerCongruence r u v) : (3:ℤ)^r + 1 ≤ frobeniusNorm u v := by
  have hv : v ≠ 0 := fun e => tower_unit_coefficient hr h (e ▸ dvd_zero _)
  have h₁ : 1 < (absDisc + 1) / 4 := by decide +kernel
  have hl := h₁.trans_le (norm_minimum.1 u v hv)
  have hd := Int.le_of_dvd (sub_pos.mpr hl) (tower_trace_norm hr h).2
  omega

theorem tower_degree {r : ℕ} {u v : ℤ} (hr : 1 ≤ r)
    (h : TowerCongruence r u v) : (3:ℤ)^(r-1) ≤ frobeniusNorm u v := by
  by_cases hr' : 2 ≤ r
  · have hp : (3:ℤ)^(r-1) ≤ 3^r :=
      pow_le_pow_right₀ (by decide) (Nat.sub_le _ _)
    exact hp.trans (by have := tower_degree_strong hr' h; omega)
  have he : r = 1 := by omega
  subst r
  rw [Nat.sub_self, pow_zero]
  by_cases hv : v = 0
  · subst v
    have hu : u ≠ 0 := by
      intro h₀
      subst u
      have hd := h.1
      norm_num at hd
    simp only [frobeniusNorm, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    have hp := sq_pos_of_ne_zero hu
    omega
  · exact (show 1 ≤ (absDisc + 1) / 4 by decide +kernel).trans (norm_minimum.1 u v hv)

/-- Every fixed degree budget eventually excludes all integral lifts,
even if a different lift can be chosen independently at each level. -/
theorem tower_exceeds_budget (M : ℤ) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ u v : ℤ, TowerCongruence r u v →
      M < frobeniusNorm u v := by
  have hp (r : ℕ) : (r:ℤ)+1 ≤ 3^r := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [Nat.cast_succ, pow_succ]
      omega
  refine ⟨M.toNat+2, ?_⟩
  intro r hr u v h
  have hu := hp r
  have hl := tower_degree_strong (by omega : 2 ≤ r) h
  omega

end CompactDualSpectrum.GridComparison.P256.Hesse

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.tower_coefficients
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.tower_unit_coefficient
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.tower_trace_norm
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.tower_degree_strong
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.tower_degree
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.tower_exceeds_budget
