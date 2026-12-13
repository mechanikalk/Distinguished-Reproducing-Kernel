import PrimeEndomorphismP256
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Frobenius powers along the 3-power tower

For π² = tπ − p, write π^(3^k) = a_k + b_k π. The first
cubing gains three factors of 3 in b. Each further cubing gains
exactly one more. These are identities in the integral coefficient
ring and do not require a basis choice on the Tate module.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse

def frobCube (a b : ℤ) : ℤ × ℤ :=
  (a^3 - 3*(pR:ℤ)*a*b^2 - (pR:ℤ)*t*b^3,
   b*(3*a^2 + 3*t*a*b + (t^2-(pR:ℤ))*b^2))

def frobPower : ℕ → ℤ × ℤ
  | 0 => (0,1)
  | k+1 => frobCube (frobPower k).1 (frobPower k).2

theorem frob_cube_eval {K : Type*} [CommRing K] (π : K)
    (hπ : π^2 - (t:K)*π + (pR:K) = 0) (a b : ℤ) :
    ((a:K)+(b:K)*π)^3 = ((frobCube a b).1:K) + ((frobCube a b).2:K)*π := by
  simp only [frobCube]
  push_cast
  linear_combination ((b:K)^2 * (3*a+b*(π+t))) * hπ

theorem frob_power_eval {K : Type*} [CommRing K] (π : K)
    (hπ : π^2 - (t:K)*π + (pR:K) = 0) (k : ℕ) :
    π^(3^k) = ((frobPower k).1:K) + ((frobPower k).2:K)*π := by
  induction k with
  | zero => simp [frobPower]
  | succ k ih => rw [pow_succ (3:ℕ), pow_mul, ih, frob_cube_eval π hπ, frobPower]

theorem frob_first : frobPower 1 = (-(pR:ℤ)*t, t^2-(pR:ℤ)) := by
  simp only [frobPower, frobCube]
  ext <;> dsimp <;> ring

private theorem frob_gain {a b : ℤ} (ha : ¬3 ∣ a) (hb : 3 ∣ b) :
    (¬3 ∣ (frobCube a b).1) ∧
    ∃ c : ℤ, (frobCube a b).2 = 3*b*c ∧ ¬3 ∣ c := by
  obtain ⟨z,rfl⟩ := hb
  have hp : Prime (3:ℤ) := by norm_num
  constructor
  · intro hd
    apply ha
    apply hp.dvd_of_dvd_pow (n := 3)
    have he : a^3 = (frobCube a (3*z)).1 +
        3*(9*(pR:ℤ)*a*z^2 + 9*(pR:ℤ)*t*z^3) := by
      simp only [frobCube]
      ring
    rw [he]
    exact dvd_add hd (dvd_mul_right _ _)
  · let c := t*a*z + (t^2-(pR:ℤ))*z^2
    refine ⟨a^2+3*c,?_,?_⟩
    · simp only [frobCube,c]
      ring
    · intro h
      apply ha
      apply hp.dvd_of_dvd_pow (n := 2)
      simpa only [add_sub_cancel_right] using dvd_sub h (dvd_mul_right (3:ℤ) c)

private theorem first_factor : ∃ c : ℤ, t^2-(pR:ℤ) = 3^3*c ∧ ¬3 ∣ c :=
  ⟨(t^2-(pR:ℤ))/27, by decide +kernel⟩

theorem frob_power_factor (k : ℕ) (hk : 1 ≤ k) :
    (¬3 ∣ (frobPower k).1) ∧
    ∃ c : ℤ, (frobPower k).2 = 3^(k+2)*c ∧ ¬3 ∣ c := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [frob_first]
    exact ⟨by decide +kernel, first_factor⟩
  | succ k _ ih =>
    obtain ⟨ha,c,hc,hu⟩ := ih
    have hb : 3 ∣ (frobPower k).2 := by
      rw [hc]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    obtain ⟨ha',d,hd,hu'⟩ := frob_gain ha hb
    rw [frobPower]
    refine ⟨ha', c*d,?_,(show Prime (3:ℤ) by norm_num).not_dvd_mul hu hu'⟩
    rw [hd,hc,show k+1+2 = k+2+1 by omega, pow_succ]
    ring

private theorem exact_valuation {a c : ℤ} (e : ℕ) (h : a = 3^e*c) (hu : ¬3 ∣ c) :
    padicValInt 3 a = e := by
  have he : a ≠ 0 :=
    h ▸ mul_ne_zero (pow_ne_zero _ (by decide : (3:ℤ) ≠ 0))
      (show c ≠ 0 from fun hz => hu (hz ▸ dvd_zero _))
  have hval (i : ℕ) : (3:ℤ)^i ∣ a ↔ i ≤ padicValInt 3 a := by
    simpa only [Nat.cast_ofNat,he,false_or] using
      padicValInt_dvd_iff_of_ne_one (by decide : (3:ℕ) ≠ 1) i a
  refine le_antisymm ?_ ((hval e).mp ⟨c,h⟩)
  by_contra! hg
  obtain ⟨d,hd⟩ := (hval (e+1)).mpr hg
  apply hu
  refine ⟨d, mul_left_cancel₀ (pow_ne_zero e (by decide : (3:ℤ) ≠ 0)) ?_⟩
  rw [← h,hd,pow_succ,mul_assoc]

theorem frob_first_valuation : padicValInt 3 (t^2-(pR:ℤ)) = 3 := by
  obtain ⟨_,h,hu⟩ := first_factor
  exact exact_valuation 3 h hu

theorem frob_power_valuation (k : ℕ) (hk : 1 ≤ k) :
    padicValInt 3 (frobPower k).2 = k+2 := by
  obtain ⟨_,h,hu⟩ := (frob_power_factor k hk).2
  exact exact_valuation (k+2) h hu

/-- A single element generates a commutative subring even when the
ambient ring is a matrix algebra. -/
theorem frob_power_ring {K : Type*} [Ring K] (π : K)
    (hπ : π^2 - (t:K)*π + (pR:K) = 0) (k : ℕ) :
    π^(3^k) = ((frobPower k).1:K) + ((frobPower k).2:K)*π := by
  let S := Subring.closure ({π} : Set K)
  letI : CommRing S := Subring.closureCommRingOfComm (s := {π}) (by simp)
  let x : S := ⟨π,Subring.subset_closure (Set.mem_singleton _)⟩
  have hx : x^2 - (t:S)*x + (pR:S) = 0 := by
    apply (show Function.Injective S.subtype from Subtype.val_injective)
    rw [map_add,map_sub,map_pow,map_mul,map_intCast,map_natCast,map_zero]
    exact hπ
  have h := congrArg S.subtype (frob_power_eval x hx k)
  rw [map_pow,map_add,map_mul,map_intCast,map_intCast] at h
  exact h

theorem frob_power_commutator {K : Type*} [Ring K] (π M : K)
    (hπ : π^2 - (t:K)*π + (pR:K) = 0) (k : ℕ) :
    π^(3^k)*M - M*π^(3^k) = ((frobPower k).2:K)*(π*M-M*π) := by
  rw [frob_power_ring π hπ,add_mul,mul_add,
    (Int.cast_commute _ M).eq,add_sub_add_left_eq_sub,
    ← mul_assoc M,← (Int.cast_commute _ M).eq,mul_assoc,mul_assoc,mul_sub]

end CompactDualSpectrum.GridComparison.P256.Hesse

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.frob_cube_eval
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.frob_power_eval
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.frob_first
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.frob_power_factor
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.frob_first_valuation
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.frob_power_valuation
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.frob_power_ring
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.frob_power_commutator
