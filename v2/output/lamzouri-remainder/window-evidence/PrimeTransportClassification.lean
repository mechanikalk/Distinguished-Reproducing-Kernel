import PrimeTransportProjective
import PrimeTransportCard
import PrimeTransportSigns

/-!
# Exact projective scalar classification over the 3-adic field

The encoding may depend on the scalar. Conversely one sign-compatible
choice of directions works for both permitted residues.
-/

namespace CompactDualSpectrum.Transport

open CompactDualSpectrum.GridComparison
local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : Fact nR.Prime := ⟨order_prime⟩
local instance : Finite P256.E.Point := finite_curve

/-- A genuine projectivity of the 3-adic line in some separating encoding. -/
def Projectivity {A : Type*} (f : A → A) : Prop :=
  ∃ (X Y : A → ℚ_[3]) (a b c d : ℚ_[3]),
    (∀ x y, X x * Y y = Y x * X y → x = y) ∧ a*d-b*c ≠ 0 ∧
    ∀ x, ∃ t : ℚ_[3], t ≠ 0 ∧ X (f x) = t*(a*X x + b*Y x) ∧
      Y (f x) = t*(c*X x+d*Y x)

theorem scalars_mod_order (k l : ℕ) (h : (k : ZMod nR) = (l : ZMod nR))
    (P : P256.E.Point) : k • P = l • P := by
  have hd := addOrderOf_dvd_natCard P
  rw [card_points] at hd
  exact nsmul_eq_nsmul_iff_modEq.mpr
    (Nat.ModEq.of_dvd hd ((ZMod.natCast_eq_natCast_iff k l nR).mp h))

theorem sign_directions :
    ∃ z : P256.E.Point → ℚ_[3], Function.Injective z ∧ ∀ P, z (-P) = -z P := by
  apply exists_sign_coordinate
  intro P h
  apply no_two_torsion
  rw [two_nsmul, add_eq_zero_iff_eq_neg, h]

/-- Exact classification of natural scalar endomorphisms up to change of encoding. -/
theorem projective_scalar_iff (k : ℕ) :
    Projectivity (fun P : P256.E.Point => k • P) ↔
      (k : ZMod nR) = 1 ∨ (k : ZMod nR) = -1 := by
  constructor
  · rintro ⟨X,Y,a,b,c,d,sep,hd,step⟩
    have h := mobius_square (fun P : P256.E.Point => k • P) (by simp)
      X Y sep a b c d hd step basePoint
    apply sq_eq_one_iff.mp
    apply (scalar_return_iff basePoint base_order k 2).mp
    exact h
  · intro hk
    obtain ⟨z,hz,hs⟩ := sign_directions
    have sep : ∀ x y, z x * 1 = 1 * z y → x = y := by
      intro x y h
      exact hz (by simpa using h)
    rcases hk with hk | hk
    · refine ⟨z,fun _ => 1,1,0,0,1,sep,by simp,?_⟩
      intro P
      have he : k • P = P := by
        simpa using scalars_mod_order k 1 (by simpa using hk) P
      exact ⟨1,one_ne_zero,by simp [he],by simp⟩
    · refine ⟨z,fun _ => 1,-1,0,0,1,sep,by simp,?_⟩
      intro P
      have he : k • P = -P := by
        rw [← add_eq_zero_iff_eq_neg, ← succ_nsmul]
        simpa using scalars_mod_order (k+1) 0 (by simp [hk]) P
      exact ⟨1,one_ne_zero,by simp [he,hs],by simp⟩

#print axioms scalars_mod_order
#print axioms sign_directions
#print axioms projective_scalar_iff

end CompactDualSpectrum.Transport
