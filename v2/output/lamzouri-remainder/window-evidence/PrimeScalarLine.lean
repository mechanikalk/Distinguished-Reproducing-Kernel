import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Scalar lines intersect a phase orbit in at most one point

In the algebra δ² = −3, write a direction as w = a + bδ. A norm-one
phase u + vδ with u = 1 modulo 3 cannot move m w to a different
point n w on the same scalar line. This also holds at finite precision
when the direction and the two scalars can all be nonunits.
-/

namespace CompactDualSpectrum.PrimeDistance

section Ring
variable {R : Type*} [CommRing R]

private theorem fixed_scalar {u v x y : R}
    (hn : u^2 + 3*v^2 = 1) (hu : IsUnit (u+1))
    (hz : 3*v*x = 0) (he : u*x = y) : x = y := by
  apply hu.mul_left_cancel
  linear_combination (u+1)*he - x*hn + v*hz

/-- A ring-theoretic version in two coordinate charts. -/
theorem scalar_line_rigidity {u v a b m n : R}
    (hn : u^2 + 3*v^2 = 1) (hu : IsUnit (u+1))
    (ht : ∀ t : R, IsUnit (1 + 3*t^2)) (hd : a ∣ b ∨ 3*b ∣ a)
    (h₁ : u*(m*a) - 3*v*(m*b) = n*a)
    (h₂ : v*(m*a) + u*(m*b) = n*b) :
    m*a = n*a ∧ m*b = n*b := by
  rcases hd with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · have hz : 3*v*(m*a) = 0 := by
      apply (ht t).mul_left_cancel
      linear_combination 3*h₂ - 3*t*h₁
    have he : u*(m*a) = n*a := by linear_combination h₁ + t*hz
    have h := fixed_scalar hn hu hz he
    exact ⟨h,by rw [← mul_assoc,h,mul_assoc]⟩
  · have hz : 3*v*(m*b) = 0 := by
      apply (ht t).mul_left_cancel
      linear_combination 3*t*h₂ - h₁
    have he : u*(m*b) = n*b := by linear_combination h₂ - t*hz
    have h := fixed_scalar hn hu hz he
    exact ⟨by linear_combination (3*t)*h,h⟩

end Ring

abbrev ScalarRing (r : ℕ) := ZMod (3^(r+1))

def modThree (r : ℕ) : ScalarRing r →+* ZMod 3 :=
  ZMod.castHom (by simp [pow_succ]) _

variable {r : ℕ}

private theorem unit_nat {a : ℕ} (h : ¬3 ∣ a) : IsUnit (a : ScalarRing r) :=
  (ZMod.isUnit_iff_coprime a _).mpr
    ((Nat.prime_three.coprime_iff_not_dvd.mpr h).symm.pow_right _)

private theorem scalar_unit {a : ScalarRing r} (h : modThree r a ≠ 0) : IsUnit a := by
  obtain ⟨x,rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [map_natCast] at h
  exact unit_nat (mt (ZMod.natCast_eq_zero_iff x 3).mpr h)

/-- Pull back the coordinates to natural numbers and remove their gcd.
Either the first primitive coordinate is a unit, or the second is a
unit and the first is divisible by three. -/
theorem scalar_dichotomy (a b : ScalarRing r) : a ∣ b ∨ 3*b ∣ a := by
  obtain ⟨x,rfl⟩ := ZMod.natCast_zmod_surjective a
  obtain ⟨y,rfl⟩ := ZMod.natCast_zmod_surjective b
  obtain ⟨c,d,hcd,hx,hy⟩ := Nat.exists_coprime x y
  have aux (g : ℕ) : (c:ScalarRing r)*g ∣ d*g ∨ (3:ScalarRing r)*(d*g) ∣ c*g := by
    by_cases h : 3 ∣ c
    · right
      have hd : ¬3 ∣ d := by
        intro h'
        have h₃ := Nat.dvd_gcd h h'
        rw [hcd.gcd_eq_one] at h₃
        exact (by decide : ¬3 ∣ 1) h₃
      have hu : IsUnit (d : ScalarRing r) := unit_nat hd
      rw [← mul_assoc, mul_comm (3:ScalarRing r)]
      apply mul_dvd_mul_right
      obtain ⟨k,hk⟩ := h
      obtain ⟨z,hz⟩ := hu.exists_right_inv
      refine ⟨z*k,?_⟩
      rw [hk,Nat.cast_mul,Nat.cast_ofNat]
      linear_combination -3*k*hz
    · left
      exact mul_dvd_mul_right (unit_nat h).dvd _
  have e := aux (x.gcd y)
  rw [← Nat.cast_mul, ← Nat.cast_mul, ← hx, ← hy] at e
  exact e

theorem finite_scalar_line {u v a b m n : ScalarRing r}
    (hn : u^2 + 3*v^2 = 1) (hu : modThree r u = 1)
    (h₁ : u*(m*a) - 3*v*(m*b) = n*a)
    (h₂ : v*(m*a) + u*(m*b) = n*b) :
    m*a = n*a ∧ m*b = n*b := by
  apply scalar_line_rigidity hn _ _ (scalar_dichotomy a b) h₁ h₂
  · apply scalar_unit
    rw [map_add,hu,map_one]
    decide
  · intro t
    apply scalar_unit
    rw [map_add,map_one,map_mul,map_ofNat,show (3:ZMod 3) = 0 by decide,zero_mul,add_zero]
    exact one_ne_zero

theorem finite_unit_scalar {u v a b m n : ScalarRing r}
    (hn : u^2 + 3*v^2 = 1) (hu : modThree r u = 1) (ha : IsUnit a)
    (h₁ : u*(m*a) - 3*v*(m*b) = n*a)
    (h₂ : v*(m*a) + u*(m*b) = n*b) :
    m = n :=
  ha.mul_right_cancel (finite_scalar_line hn hu h₁ h₂).1

def scalarTurn (u v : ScalarRing r) (z : ScalarRing r × ScalarRing r) :=
  (u*z.1 - 3*v*z.2, v*z.1 + u*z.2)

theorem scalar_turn_iterate {u v : ScalarRing r}
    (hn : u^2 + 3*v^2 = 1) (hu : modThree r u = 1) (k : ℕ) :
    ∃ s t : ScalarRing r, s^2 + 3*t^2 = 1 ∧ modThree r s = 1 ∧
      (scalarTurn u v)^[k] = scalarTurn s t := by
  induction k with
  | zero =>
    refine ⟨1,0,by simp,map_one _,?_⟩
    funext z
    simp [scalarTurn]
  | succ k ih =>
    obtain ⟨s,t,hst,hs,hk⟩ := ih
    refine ⟨u*s-3*v*t,v*s+u*t,?_,?_,?_⟩
    · linear_combination (s^2+3*t^2)*hn + hst
    · rw [map_sub,map_mul,map_mul,map_mul,map_ofNat,hu,hs,show (3:ZMod 3) = 0 by decide]
      simp
    · rw [Function.iterate_succ',hk]
      funext z
      simp [scalarTurn]
      constructor <;> ring

/-- Quotienting by all the iterates of this phase identifies two points
on a fixed scalar line exactly when they were already the same point. -/
theorem scalar_orbit_iff {u v : ScalarRing r}
    (hn : u^2 + 3*v^2 = 1) (hu : modThree r u = 1)
    (a b m n : ScalarRing r) :
    (∃ k : ℕ, (scalarTurn u v)^[k] (m*a,m*b) = (n*a,n*b)) ↔
    (m*a = n*a ∧ m*b = n*b) := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨s,t,hst,hs,hk⟩ := scalar_turn_iterate hn hu k
    rw [hk] at h
    exact finite_scalar_line hst hs (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro ⟨ha,hb⟩
    exact ⟨0,Prod.ext ha hb⟩

end CompactDualSpectrum.PrimeDistance

#print axioms CompactDualSpectrum.PrimeDistance.scalar_line_rigidity
#print axioms CompactDualSpectrum.PrimeDistance.scalar_dichotomy
#print axioms CompactDualSpectrum.PrimeDistance.finite_scalar_line
#print axioms CompactDualSpectrum.PrimeDistance.finite_unit_scalar
#print axioms CompactDualSpectrum.PrimeDistance.scalar_turn_iterate
#print axioms CompactDualSpectrum.PrimeDistance.scalar_orbit_iff

