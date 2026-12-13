import PrimeTransportClassification
import PrimeTransportFormula
import PrimeTransportRigid
import PrimeTransportSolinas
import PrimeTransportTranslate

/-!
# P-256 in quadratic projective coordinates

This module gathers the transported group laws and the conclusions for
fixed matrices in the different coefficient systems. The two adic
classifications have different quantifiers on the encoding.
-/
namespace CompactDualSpectrum.Transport
open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.GridComparison.P256
local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- The given packed representatives, up to arbitrary point-dependent scaling. -/
def ActsOnPacked (k : ℕ) : Prop :=
  ∃ a b c d : ℚ_[3], a*d-b*c ≠ 0 ∧
    ∀ P : E.Point, ∃ t : ℚ_[3], t ≠ 0 ∧
      (direction (k • P)).1 = t * (a * (direction P).1 + b * (direction P).2) ∧
      (direction (k • P)).2 = t * (c * (direction P).1 + d * (direction P).2)

/-- Only the identity scalar acts by a projectivity on the packed chart. -/
theorem packed_projective_iff (k : ℕ) : ActsOnPacked k ↔ (k : ZMod nR) = 1 := by
  constructor
  · rintro ⟨a,b,c,d,hd,step⟩
    have model : Projectivity (fun P : E.Point => k • P) :=
      ⟨fun P => (direction P).1, fun P => (direction P).2, a,b,c,d,
        direction_separates, hd, step⟩
    rcases (projective_scalar_iff k).mp model with h | h
    · exact h
    · exfalso
      apply packed_no_neg a b c d
      intro P
      have he : k • P = -P := by
        rw [← add_eq_zero_iff_eq_neg, ← succ_nsmul]
        simpa using scalars_mod_order (k+1) 0 (by simp [h]) P
      rw [← he]
      exact step P
  · intro h
    refine ⟨1,0,0,1,by simp,?_⟩
    intro P
    have he : k • P = P := by
      simpa using scalars_mod_order k 1 (by simpa using h) P
    exact ⟨1,one_ne_zero,by simp [he],by simp [he]⟩

/-- No choice of separating directions gives a fixed projectivity for doubling.
The adic conclusion even allows singular matrices. -/
theorem doubling_obstruction :
    let f := fun P : E.Point => (2 : ℕ) • P
    (¬ AdicModel f) ∧ (∀ r : ℕ, ¬ FiniteModel r f) ∧ ¬ SolinasModel f :=
  ⟨p256_no_adic_double, p256_no_finite_double, solinas_no_double⟩

/-- All nonzero translations have the same obstruction as the generator. -/
theorem translation_obstruction (Q : E.Point) (hne : Q ≠ 0) :
    let f := fun P : E.Point => P + Q
    (¬ AdicModel f) ∧ (∀ r : ℕ, ¬ FiniteModel r f) ∧ ¬ SolinasModel f := by
  letI : Fact nR.Prime := ⟨order_prime⟩
  have hd := addOrderOf_dvd_natCard Q
  rw [card_points] at hd
  have ho := addOrderOf_eq_prime (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd) hne
  refine ⟨adic_no_translate Q ho, finite_no_translate Q ho, ?_⟩
  intro model
  have h := model.period 0
  rw [iterate_translate, ← addOrderOf_dvd_iff_nsmul_eq_zero, ho] at h
  exact order_prime.ne_one (solinas_period_coprime.eq_one_of_dvd h)

#print axioms packed_projective_iff
#print axioms doubling_obstruction
#print axioms translation_obstruction

end CompactDualSpectrum.Transport
