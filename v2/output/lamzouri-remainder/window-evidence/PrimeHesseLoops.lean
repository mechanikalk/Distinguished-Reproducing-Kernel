import PrimeHesseCycle
import PrimeHesseParameters
import PrimeHesseFinite
import PrimeHesseNorm
import PrimeHesseLocal

/-!
# Closing a path through the Hesse pencil

The algebraic direction uses the rational Frobenius field. The finite
direction uses only coprimality, so it applies even when the chosen
geometric maps are specified to arbitrarily high finite 3-power level.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse

/-- Any closed chain giving a cubic root of unity in the rational
endomorphism field necessarily gives the identity. -/
theorem cm_loop_cube {K : Type*} [Field K] [CharZero K] (π : K)
    (hπ : π^2 - (t : K)*π + (pR : K) = 0) (u v : ℚ)
    (h : ((u : K) + (v : K)*π)^3 = 1) :
    (u : K) + (v : K)*π = 1 := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (((u : K) + (v : K)*π) - 1) *
    (((u : K) + (v : K)*π)^2 + ((u : K) + (v : K)*π) + 1) = 0 by
      linear_combination h)).resolve_right
  exact cm_no_third_root π hπ u v

/-- A geometric input assigns to an allowable flex map the member
it identifies with E. Negating the map leaves that member unchanged.
The missing parameter (none) denotes the original cubic. -/
theorem finite_pencil_exhaustion (fiber : Mat3 → Option F)
    (he : fiber 1 = none) (hs : ∀ M, fiber (-M) = fiber M)
    (hlift : ∀ a : F, SameJ a → ∃ M : Mat3, M * (-turn) = (-turn) * M ∧
      M.det ≠ 0 ∧ fiber M = some a) :
    (∀ a : F, SameJ a ↔ a = first ∨ a = second) ∧
    (∀ m : F, SameJ (-m^2) ↔ -m^2 = first) := by
  have htwo (a : F) (ha : SameJ a) : some a = fiber turn ∨ some a = fiber (turn^2) := by
    obtain ⟨M,hc,hu,hm⟩ := hlift a ha
    have h := at_most_three fiber hs M hc hu
    rw [hm,he] at h
    exact h.resolve_left (by simp)
  apply unique_slope_member
  intro a b c ha hb hc
  rcases htwo a ha with ha'|ha' <;> rcases htwo b hb with hb'|hb' <;>
    rcases htwo c hc with hc'|hc' <;> grind

variable {A : Type*} [AddCommGroup A]

/-- The geometric class of integer linear combinations of f and g
allows their restrictions to the two coprime torsion groups to vary
independently. The statement does not require choosing an eigenvalue. -/
theorem restrictions_independent (f g : A →+ A) (k : ℕ) :
    ∃ a b : ℤ, (∀ x : A, (3^k : ℕ) • x = 0 → a • f x + b • g x = f x) ∧
      (∀ x : A, nR • x = 0 → a • f x + b • g x = g x) := by
  have hc : nR.Coprime (3^k) := Nat.Coprime.pow_right k (by decide +kernel)
  let a := (nR : ℤ) * Nat.gcdA nR (3^k)
  let b := ((3^k : ℕ) : ℤ) * Nat.gcdB nR (3^k)
  have hab : a+b = 1 := by
    unfold a b
    rw [← Nat.gcd_eq_gcd_ab, hc.gcd_eq_one, Nat.cast_one]
  have ha (x : A) (hx : nR • x = 0) : a • x = 0 := by
    unfold a
    rw [mul_comm, mul_smul, natCast_zsmul, hx, smul_zero]
  have hb (x : A) (hx : (3^k : ℕ) • x = 0) : b • x = 0 := by
    unfold b
    rw [mul_comm, mul_smul, natCast_zsmul, hx, smul_zero]
  refine ⟨a,b,?_,?_⟩
  · intro x hx
    have ha' : a • x = x := by
      have h := congrArg (fun c : ℤ => c • x) hab
      simpa only [add_smul, hb x hx, add_zero, one_smul] using h
    rw [← map_zsmul, ← map_zsmul, ha', hb x hx, map_zero, add_zero]
  · intro x hx
    have hb' : b • x = x := by
      have h := congrArg (fun c : ℤ => c • x) hab
      simpa only [add_smul, ha x hx, zero_add, one_smul] using h
    rw [← map_zsmul, ← map_zsmul, ha x hx, hb', map_zero, zero_add]

end CompactDualSpectrum.GridComparison.P256.Hesse

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.cm_loop_cube
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.finite_pencil_exhaustion
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.restrictions_independent
