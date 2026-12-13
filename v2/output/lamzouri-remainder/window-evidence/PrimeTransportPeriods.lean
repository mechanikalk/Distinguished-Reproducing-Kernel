import PrimeTransportOrder
import PrimeTransportFinite
import Mathlib.FieldTheory.Finite.Basic

/-!
# Periods at the public P-256 order

The order hypothesis is on one point. The coordinates need only separate
points at this one precision. They may be chosen afresh at each level.
-/
namespace CompactDualSpectrum.Transport

open CompactDualSpectrum.GridComparison

variable {A : Type*}

def FiniteModel (r : ℕ) (f : A → A) : Prop :=
  ∃ (v : A → Fin 2 → ZMod (3^(r+1))) (M : Matrix (Fin 2) (Fin 2) (ZMod (3^(r+1)))),
    IsUnit M ∧
    (∀ x y, (∃ u : (ZMod (3^(r+1)))ˣ, v x = (u : ZMod (3^(r+1))) • v y) → x = y) ∧
    ∀ x, ∃ u : (ZMod (3^(r+1)))ˣ, v (f x) = (u : ZMod (3^(r+1))) • M.mulVec (v x)

theorem FiniteModel.period {r : ℕ} {f : A → A} (h : FiniteModel r f) (x : A) :
    f^[48 * 3^r] x = x := by
  obtain ⟨v,M,hM,sep,step⟩ := h
  exact finite_projective_period r f v sep M hM step x

variable [AddCommGroup A]

theorem iterate_scalar (k j : ℕ) (G : A) :
    (fun P : A => k • P)^[j] G = (k ^ j) • G := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]

theorem iterate_translate (j : ℕ) (G : A) :
    (fun P : A => P + G)^[j] 0 = j • G := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, succ_nsmul]

theorem scalar_return_iff (G : A) (ho : addOrderOf G = nR) (k j : ℕ) :
    (fun P : A => k • P)^[j] G = G ↔ (k : ZMod nR)^j = 1 := by
  rw [iterate_scalar]
  have h := nsmul_eq_nsmul_iff_modEq (x := G) (n := k ^ j) (m := 1)
  rw [one_smul, ho, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one] at h
  exact h

/-- Intersect the two period bounds to eliminate the extra powers of three. -/
theorem bound_period {m : ℕ} (r : ℕ) (h : m ∣ 48 * 3^r) (hn : m ∣ nR-1) :
    m ∣ 48 := by
  have hc : Nat.Coprime ((nR-1)/3) 3 := by decide +kernel
  have h' : m ∣ 48 * ((nR-1)/3) := dvd_trans hn (by decide +kernel)
  have h'' := Nat.dvd_gcd h' h
  rwa [Nat.gcd_mul_left, (hc.pow_right r).gcd_eq_one, Nat.mul_one] at h''

/-- Every representable scalar is a 48th root of unity modulo nR. -/
theorem scalar_constraint (G : A) (ho : addOrderOf G = nR)
    (k r : ℕ) (model : FiniteModel r (fun x : A => k • x)) :
    (k : ZMod nR)^48 = 1 := by
  have h := (scalar_return_iff G ho k _).mp (model.period G)
  letI : Fact nR.Prime := ⟨order_prime⟩
  have hk : (k : ZMod nR) ≠ 0 := by
    intro he
    rw [he, zero_pow (by positivity)] at h
    exact zero_ne_one h
  rw [← orderOf_dvd_iff_pow_eq_one]
  exact bound_period r (orderOf_dvd_iff_pow_eq_one.mpr h)
    (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hk))

theorem finite_no_translate (G : A) (ho : addOrderOf G = nR)
    (r : ℕ) : ¬ FiniteModel r (fun x : A => x+G) := by
  intro model
  have hp := model.period 0
  rw [iterate_translate, ← addOrderOf_dvd_iff_nsmul_eq_zero, ho] at hp
  have hc : Nat.Coprime nR 48 := by decide +kernel
  have hc' : Nat.Coprime nR 3 := by decide +kernel
  exact (show nR ≠ 1 by decide +kernel)
    ((hc.mul_right (hc'.pow_right r)).eq_one_of_dvd hp)

theorem finite_no_double (G : A) (ho : addOrderOf G = nR)
    (r : ℕ) : ¬ FiniteModel r (fun x : A => (2 : ℕ) • x) := by
  intro model
  have h := scalar_constraint G ho 2 r model
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod nR),
    ZMod.natCast_eq_natCast_iff] at h
  exact (show ¬ (2^48 ≡ 1 [MOD nR]) by decide +kernel) h

#print axioms scalar_return_iff
#print axioms bound_period
#print axioms scalar_constraint
#print axioms finite_no_translate
#print axioms finite_no_double

end CompactDualSpectrum.Transport
