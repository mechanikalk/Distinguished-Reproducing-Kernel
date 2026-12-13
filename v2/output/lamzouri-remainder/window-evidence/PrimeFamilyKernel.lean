import PrimeFamilyLinear
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Norm-one phases above the identity modulo 27

For a phase a + bδ with δ² = −3, only b needs to be recorded.
Two possible values of a would have the same square and their sum
would be a unit, since both reduce to 1.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.Hesse.Family

def Phase {R : Type*} [CommRing R] (M : Mat R) : Prop :=
  (∃ a b, M = P a b) ∧ M.det = 1

abbrev Layer (m : ℕ) := ZMod (3^(m+3))

private theorem dvd_layer (m : ℕ) : 27 ∣ 3^(m+3) := by
  rw [pow_add]
  exact dvd_mul_left (3^3) (3^m)

def mod27 (m : ℕ) : Layer m →+* ZMod 27 :=
  ZMod.castHom (dvd_layer m) (ZMod 27)

private theorem card_digits27 (m : ℕ) :
    Nat.card (mod27 m).toAddMonoidHom.ker = 3^m := by
  have hs : Function.Surjective (mod27 m).toAddMonoidHom :=
    ZMod.castHom_surjective (dvd_layer m)
  have hq := Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective (mod27 m).toAddMonoidHom hs).toEquiv
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (mod27 m).toAddMonoidHom.ker
  have hL : Nat.card (Layer m) = 3^(m+3) := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have h27 : Nat.card (ZMod 27) = 27 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hq, hL, h27] at h
  conv_lhs at h => rw [pow_add, mul_comm]
  exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27) h).symm

private theorem unit_of_two27 {m : ℕ} {x : Layer m}
    (h : mod27 m x = 1 + 1) : IsUnit x := by
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  have h3 := congrArg (ZMod.castHom (by decide : 3 ∣ 27) (ZMod 3)) h
  rw [map_natCast, map_natCast, map_add, map_one] at h3
  have hn : (a : ZMod 3) ≠ 0 := by rw [h3]; decide
  exact (ZMod.isUnit_iff_coprime a _).mpr
    ((Nat.prime_three.coprime_iff_not_dvd.mpr
      (mt (ZMod.natCast_eq_zero_iff a 3).mpr hn)).symm.pow_right _)

/-- In the identity fiber, the lower-left entry determines the phase. -/
theorem kernel_bound (m : ℕ) :
    Nat.card {M : Mat (Layer m) // Phase M ∧ (mod27 m).mapMatrix M = 1} ≤ 3^m := by
  let f : {M : Mat (Layer m) // Phase M ∧ (mod27 m).mapMatrix M = 1} →
      (mod27 m).toAddMonoidHom.ker := fun M => ⟨M.val 1 0, by
    change (mod27 m).mapMatrix M.val 1 0 = 0
    rw [M.property.2]
    simp⟩
  rw [← card_digits27 m]
  apply Nat.card_le_card_of_injective f
  rintro ⟨X, ⟨⟨a, b, rfl⟩, hx⟩, hrx⟩ ⟨Y, ⟨⟨c, d, rfl⟩, hy⟩, hry⟩ he
  have hb : b = d := congrArg Subtype.val he
  subst d
  have ha : mod27 m a = 1 := by
    change (mod27 m).mapMatrix (P a b) 0 0 = 1
    rw [hrx]
    simp
  have hc : mod27 m c = 1 := by
    change (mod27 m).mapMatrix (P c b) 0 0 = 1
    rw [hry]
    simp
  have hu : IsUnit (a + c) := unit_of_two27 (by rw [map_add, ha, hc])
  have hs := hx.trans hy.symm
  rw [P_det, P_det, qNorm, qNorm] at hs
  have hac : a = c := by
    apply hu.mul_right_cancel
    linear_combination hs
  exact Subtype.ext (congrArg (fun z => P z b) hac)

#print axioms kernel_bound

end CompactDualSpectrum.GridComparison.P256.Hesse.Family
