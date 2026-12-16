import RationalRaw

/-! Compute the sign and reciprocal of a signed fraction before normalization. -/
set_option autoImplicit false
namespace Concise.FieldModel.Rational.Raw
open Diff

theorem nonnegative_rep (x : Raw) (h : x.num.b ≤ x.num.a) :
    eqv x ⟨⟨x.num.a-x.num.b, 0⟩, x.den, x.pos⟩ := by
  apply bal_scale (y := ⟨x.num.a-x.num.b, 0⟩)
  exact (N.add_sub_of_le h).symm

theorem negative_rep (x : Raw) (h : x.num.a < x.num.b) :
    eqv x ⟨⟨0, x.num.b-x.num.a⟩, x.den, x.pos⟩ := by
  apply bal_scale (y := ⟨0, x.num.b-x.num.a⟩)
  exact N.add_sub_of_le (Nat.le_of_lt h)

def signs (x : Raw) :
    (Σ a : Nat, PLift (eqv x ⟨⟨a,0⟩,x.den,x.pos⟩)) ⊕
    (Σ a : Nat, PLift (0 < a ∧ eqv x ⟨⟨0,a⟩,x.den,x.pos⟩)) :=
  if h : x.num.a < x.num.b then
    .inr ⟨_, ⟨N.sub_pos_of_lt h, negative_rep x h⟩⟩
  else
    .inl ⟨_, ⟨nonnegative_rep x (Nat.le_of_not_lt h)⟩⟩

theorem swapped (a d : Nat) (ha : 0 < a) (hd : 0 < d) :
    eqv (times ⟨⟨a,0⟩,d,hd⟩ ⟨⟨d,0⟩,a,ha⟩) one := by
  change ((a*d+0*0)*1)+(0*(d*a)) = ((a*0+0*d)*1)+(1*(d*a))
  rw [Nat.mul_one, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero,
      Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.mul_comm]

theorem swapped_neg (a d : Nat) (ha : 0 < a) (hd : 0 < d) :
    eqv (times ⟨⟨0,a⟩,d,hd⟩ ⟨⟨0,d⟩,a,ha⟩) one := by
  change ((0*0+a*d)*1)+(0*(d*a)) = ((0*d+a*0)*1)+(1*(d*a))
  rw [Nat.mul_one, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero,
      Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add, Nat.add_zero, Nat.mul_comm]

def inverse (x : Raw) :
    {y : Raw // (eqv x zero → eqv y zero) ∧ (¬eqv x zero → eqv (times x y) one)} :=
  if h : x.num.a < x.num.b then
    let ha := N.sub_pos_of_lt h
    ⟨⟨⟨0,x.den⟩, _, ha⟩,
      fun z => (Nat.ne_of_lt h ((eqv_zero _).mp z)).elim,
      fun _ => trans (times_congr (negative_rep x h) (refl _)) (swapped_neg _ _ ha x.pos)⟩
  else if k : x.num.b < x.num.a then
    let ha := N.sub_pos_of_lt k
    ⟨⟨⟨x.den,0⟩, _, ha⟩,
      fun z => (Nat.ne_of_lt k ((eqv_zero _).mp z).symm).elim,
      fun _ => trans (times_congr (nonnegative_rep x (Nat.le_of_lt k)) (refl _))
        (swapped _ _ ha x.pos)⟩
  else
    ⟨zero, fun _ => refl _, fun ne =>
      (ne ((eqv_zero x).mpr (Nat.le_antisymm (Nat.le_of_not_lt k) (Nat.le_of_not_lt h)))).elim⟩

def recip (x : Raw) : Raw := (inverse x).val

theorem recip_zero (x : Raw) (h : eqv x zero) : eqv (recip x) zero :=
  (inverse x).property.1 h

theorem times_recip (x : Raw) (h : ¬eqv x zero) : eqv (times x (recip x)) one :=
  (inverse x).property.2 h

#print axioms nonnegative_rep
#print axioms negative_rep
#print axioms signs
#print axioms swapped
#print axioms swapped_neg
#print axioms inverse
#print axioms recip
#print axioms recip_zero
#print axioms times_recip
end Concise.FieldModel.Rational.Raw
