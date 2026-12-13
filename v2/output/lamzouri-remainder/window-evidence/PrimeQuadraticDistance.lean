import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Ring

/-!
# The quadratic chart cannot have nonconstant stationary distances

This proof concerns the additive group of any prime cardinality above
three. The chart assignment need not be additive, continuous, injective,
algebraic or equivariant. Only the divisibility tests on differences are
required to be invariant under simultaneous translation.
-/

namespace CompactDualSpectrum.PrimeDistance

noncomputable section
variable {A : Type*} [AddCommGroup A]

/-- A translation-invariant partition of a prime-order group into at
most three classes must be trivial if the group has more than three points. -/
theorem three_colors (hp : (Nat.card A).Prime) (hs : 3 < Nat.card A)
    (f : A → ZMod 3) (hf : ∀ x y z, f x = f y → f (x+z) = f (y+z)) (x : A) :
    f x = f 0 := by
  letI : Fact (Nat.card A).Prime := ⟨hp⟩
  let H : AddSubgroup A := {
    carrier := {a | f a = f 0}
    zero_mem' := rfl
    add_mem' := by
      intro a b ha hb
      have h := hf a 0 b ha
      rw [zero_add] at h
      exact h.trans hb
    neg_mem' := by
      intro a ha
      have h := hf a 0 (-a) ha
      rw [add_neg_cancel,zero_add] at h
      exact h.symm
  }
  rcases H.eq_bot_or_eq_top_of_prime_card with h|h
  · have hi : Function.Injective f := by
      intro a b he
      have g := hf a b (-b) he
      rw [add_neg_cancel,← sub_eq_add_neg] at g
      have hm : a - b ∈ H := g
      rw [h,AddSubgroup.mem_bot] at hm
      exact sub_eq_zero.mp hm
    have hc := Nat.card_le_card_of_injective f hi
    rw [Nat.card_eq_fintype_card (α := ZMod 3), ZMod.card] at hc
    exact (hs.not_ge hc).elim
  · change x ∈ H
    rw [h]
    exact AddSubgroup.mem_top _

abbrev Z3 := ℤ_[3]

def Q (u v : Z3) : Z3 := u^2 + 3*v^2

def Stationary (a b : A → Z3) : Prop :=
  ∀ k : ℕ, ∀ x y z, (3:Z3)^k ∣ Q (a x - a y) (b x - b y) →
    (3:Z3)^k ∣ Q (a (x+z) - a (y+z)) (b (x+z) - b (y+z))

private theorem mod_zero (x : Z3) : PadicInt.toZMod x = 0 ↔ (3:Z3) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  rfl

private theorem first_digit (a b c d : Z3) :
    (3:Z3) ∣ Q (a-c) (b-d) ↔ PadicInt.toZMod a = PadicInt.toZMod c := by
  rw [← mod_zero, Q, map_add, map_pow, map_sub, map_mul, map_ofNat,
    show (3:ZMod 3) = 0 by decide, zero_mul, add_zero, sq_eq_zero_iff, sub_eq_zero]

/-- Remove one digit in the ramified quadratic ring by exchanging the
coordinates and dividing the old first coordinate by three. -/
theorem one_digit (hp : (Nat.card A).Prime) (hs : 3 < Nat.card A)
    {a b : A → Z3} (h : Stationary a b) :
    ∃ u : A → Z3, (∀ x, a x - a 0 = 3*u x) ∧ Stationary b u := by
  have hf (x y z : A) (he : PadicInt.toZMod (a x) = PadicInt.toZMod (a y)) :
      PadicInt.toZMod (a (x+z)) = PadicInt.toZMod (a (y+z)) := by
    have g := h 1 x y z
    rw [pow_one,first_digit,first_digit] at g
    exact g he
  have hd (x : A) : (3:Z3) ∣ a x - a 0 := by
    rw [← mod_zero,map_sub,sub_eq_zero]
    exact three_colors hp hs (fun q => PadicInt.toZMod (a q)) hf x
  choose u hu using hd
  refine ⟨u,hu,?_⟩
  have he (x y : A) : Q (a x-a y) (b x-b y) = 3 * Q (b x-b y) (u x-u y) := by
    rw [show a x-a y = 3 * (u x-u y) by
      rw [mul_sub,← hu,← hu]; ring]
    unfold Q
    ring
  intro k x y z
  have g := h (k+1) x y z
  have h3 : (3:Z3) ≠ 0 := by norm_num
  rw [pow_succ', he, he (x+z), mul_dvd_mul_iff_left h3, mul_dvd_mul_iff_left h3] at g
  exact g

theorem all_digits (hp : (Nat.card A).Prime) (hs : 3 < Nat.card A)
    {a b : A → Z3} (h : Stationary a b) (k : ℕ) (x y : A) :
    (3:Z3)^k ∣ a x-a y ∧ (3:Z3)^k ∣ b x-b y := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    obtain ⟨u,hu,hs₁⟩ := one_digit hp hs h
    obtain ⟨v,hv,hs₂⟩ := one_digit hp hs hs₁
    obtain ⟨h₁,h₂⟩ := ih hs₂
    have he (f g : A → Z3) (hf : ∀ x, f x-f 0 = 3*g x) :
        f x-f y = 3*(g x-g y) := by rw [mul_sub,← hf,← hf]; ring
    rw [he a u hu, he b v hv, pow_succ']
    exact ⟨mul_dvd_mul_left _ h₁,mul_dvd_mul_left _ h₂⟩

private theorem equal_of_all {x y : Z3} (h : ∀ k : ℕ, (3:Z3)^k ∣ x-y) : x = y := by
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  exact h k

theorem chart_constant (hp : (Nat.card A).Prime) (hs : 3 < Nat.card A)
    {a b : A → Z3} (h : Stationary a b) (x y : A) :
    a x = a y ∧ b x = b y :=
  ⟨equal_of_all (fun k => (all_digits hp hs h k x y).1),
   equal_of_all (fun k => (all_digits hp hs h k x y).2)⟩

def denom (a b : Z3) : Z3 := 1 - 3*Q a b

private theorem denom_unit (a b : Z3) : IsUnit (denom a b) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  rw [denom,map_sub,map_one,map_mul,map_ofNat,show (3:ZMod 3) = 0 by decide,
    zero_mul,sub_zero]
  exact one_ne_zero

/-- The raw determinant identity is written with denominators cleared.
Retaining the unit factors does not allow translation-invariant variation. -/
theorem determinant_constant (hp : (Nat.card A).Prime) (hs : 3 < Nat.card A)
    (a b : A → Z3) (Δ : A → A → Z3)
    (hd : ∀ x y, denom (a x) (b x) * denom (a y) (b y) * Δ x y =
      -9 * Q (a x-a y) (b x-b y))
    (ht : ∀ x y z, Δ (x+z) (y+z) = Δ x y) :
    ∀ x y, a x = a y ∧ b x = b y ∧ Δ x y = 0 := by
  have hval (k : ℕ) (x y : A) :
      (3:Z3)^k ∣ Q (a x-a y) (b x-b y) ↔ (-9:Z3)*3^k ∣ Δ x y := by
    have hu := (denom_unit (a x) (b x)).mul (denom_unit (a y) (b y))
    rw [← hu.dvd_mul_left (b := Δ x y), hd, mul_dvd_mul_iff_left (by norm_num : (-9:Z3) ≠ 0)]
  have h : Stationary a b := by
    intro k x y z
    rw [hval,hval,ht]
    exact id
  intro x y
  obtain ⟨ha,hb⟩ := chart_constant hp hs h x y
  refine ⟨ha,hb,?_⟩
  apply ((denom_unit (a x) (b x)).mul (denom_unit (a y) (b y))).mul_left_cancel
  rw [hd,ha,hb]
  simp [Q]

end
end CompactDualSpectrum.PrimeDistance

#print axioms CompactDualSpectrum.PrimeDistance.three_colors
#print axioms CompactDualSpectrum.PrimeDistance.one_digit
#print axioms CompactDualSpectrum.PrimeDistance.all_digits
#print axioms CompactDualSpectrum.PrimeDistance.chart_constant
#print axioms CompactDualSpectrum.PrimeDistance.determinant_constant

