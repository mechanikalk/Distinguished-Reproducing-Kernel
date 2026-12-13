import PrimeTransportSolinas

/-!
# A projective plane over the P-256 field

Three homogeneous coordinates give a fixed invertible matrix a period
dividing the cardinality of GL₃. The two relevant gcds are unchanged
from the projective line. This argument concerns the finite base field.
-/

namespace CompactDualSpectrum.Plane

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport (basePoint base_order order_prime projective_mulVec_iterate
  scalar_return_iff iterate_translate)

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- An encoding into homogeneous triples, injective up to unit rescaling.
Allowing one exceptional zero vector makes the obstruction slightly stronger
than the corresponding statement for ordinary projective points. -/
def SolinasModel (f : P256.E.Point → P256.E.Point) : Prop :=
  ∃ (v : P256.E.Point → Fin 3 → ZMod pR) (M : Matrix (Fin 3) (Fin 3) (ZMod pR)),
    IsUnit M ∧
    (∀ x y, (∃ u : (ZMod pR)ˣ, v x = (u : ZMod pR) • v y) → x = y) ∧
    ∀ x, ∃ u : (ZMod pR)ˣ, v (f x) = (u : ZMod pR) • M.mulVec (v x)

/-- Counting independent columns gives a common period for all invertible matrices. -/
def solinasPeriod : ℕ := (pR^3 - 1) * (pR^3 - pR) * (pR^3 - pR^2)

theorem solinas_group_card :
    Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod pR)) = solinasPeriod := by
  rw [Matrix.card_GL_field (𝔽 := ZMod pR) 3, ZMod.card, Fin.prod_univ_three]
  rfl

theorem solinas_period_gcd : Nat.gcd solinasPeriod (nR - 1) = 48 := by decide +kernel

theorem solinas_period_coprime : Nat.Coprime nR solinasPeriod := by decide +kernel

theorem SolinasModel.period {f : P256.E.Point → P256.E.Point}
    (model : SolinasModel f) (x : P256.E.Point) : f^[solinasPeriod] x = x := by
  obtain ⟨v, M, hM, sep, step⟩ := model
  have hu : hM.unit ^ solinasPeriod = 1 := by
    rw [← solinas_group_card]
    exact pow_card_eq_one'
  have hpow : M ^ solinasPeriod = 1 := by
    simpa only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] using
      congrArg Units.val hu
  obtain ⟨u, hv⟩ := projective_mulVec_iterate f v M step x solinasPeriod
  rw [hpow, Matrix.one_mulVec] at hv
  exact sep _ _ ⟨u, hv⟩

/-- Any scalar realized by one projective matrix is a 48th root of unity modulo nR. -/
theorem solinas_scalar_constraint (k : ℕ)
    (model : SolinasModel (fun x => k • x)) : (k : ZMod nR)^48 = 1 := by
  have h := (scalar_return_iff basePoint base_order k _).mp (model.period basePoint)
  letI : Fact nR.Prime := ⟨order_prime⟩
  have hk : (k : ZMod nR) ≠ 0 := by
    intro he
    rw [he, zero_pow (show solinasPeriod ≠ 0 by decide +kernel)] at h
    exact zero_ne_one h
  rw [← orderOf_dvd_iff_pow_eq_one, ← solinas_period_gcd]
  exact Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr h)
    (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hk))

/-- Doubling cannot be one fixed projective transformation of this plane. -/
theorem solinas_no_double : ¬ SolinasModel (fun x => (2 : ℕ) • x) := by
  intro model
  have h := solinas_scalar_constraint 2 model
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod nR),
    ZMod.natCast_eq_natCast_iff] at h
  exact (show ¬ (2^48 ≡ 1 [MOD nR]) by decide +kernel) h

/-- The orbit of zero under translation by the base point has incompatible period nR. -/
theorem solinas_no_translate : ¬ SolinasModel (fun x => x + basePoint) := by
  intro model
  have h := model.period 0
  rw [iterate_translate, ← addOrderOf_dvd_iff_nsmul_eq_zero, base_order] at h
  exact order_prime.ne_one (solinas_period_coprime.eq_one_of_dvd h)

#print axioms solinas_group_card
#print axioms solinas_period_gcd
#print axioms solinas_period_coprime
#print axioms SolinasModel.period
#print axioms solinas_scalar_constraint
#print axioms solinas_no_double
#print axioms solinas_no_translate

end CompactDualSpectrum.Plane
