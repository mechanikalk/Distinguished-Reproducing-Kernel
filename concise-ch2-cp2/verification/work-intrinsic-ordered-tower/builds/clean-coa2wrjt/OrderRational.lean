import OrderBase

/- The canonical fraction (a−b)/d has a decidable sign and is bounded
   above by a, since d is positive. -/
set_option autoImplicit false
set_option genInjectivity false
namespace Concise.FieldModel.Ordered
open Rational

theorem rational_prod {x y : Diff} (hx : x.nn) (hy : y.nn) : (x*y).nn := by
  change x.a*y.b + x.b*y.a ≤ x.a*y.a + x.b*y.b
  rw [← N.add_sub_of_le hx, N.add_mul, N.add_mul, Nat.add_right_comm,
    Nat.add_right_comm (x.b*y.a), Nat.add_comm (x.b*y.b)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hy) _

def rationalTotal : Total Rational.Q where
  dec x := Nat.decLe (unpack x).num.b (unpack x).num.a
  total x := by
    rcases Nat.le_total (unpack x).num.b (unpack x).num.a with h|h
    · exact .inl h
    exact .inr (nn_pack (Raw.opp (unpack x)) h)
  mul {x y} hx hy := nn_pack (Raw.times (unpack x) (unpack y))
    (rational_prod (x:=(unpack x).num) (y:=(unpack y).num) hx hy)

theorem rational_numeral (n : Nat) :
    numeral Rational.Q n = pack ⟨⟨n,0⟩,1,Nat.zero_lt_one⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change plus (numeral Rational.Q n) (pack Raw.one) = _
    rw [ih,plus_pack]
    apply congrArg pack
    refine Raw.ext ?_ rfl
    change Diff.mk (n*1+1) 0 = Diff.mk (n+1) 0
    rw [Nat.mul_one]

theorem rationalBounded : Bounded Rational.Q := by
  intro x
  let r := unpack x
  refine ⟨r.num.a,?_⟩
  change nn (plus (numeral Rational.Q r.num.a) (pack (Raw.opp r)))
  rw [rational_numeral,plus_pack]
  apply nn_pack
  change 0*r.den + r.num.a*1 ≤ r.num.a*r.den + r.num.b*1
  rw [Nat.zero_mul,Nat.zero_add]
  exact Nat.le_trans (Nat.mul_le_mul_left _ r.pos) (Nat.le_add_right _ _)

#print axioms rational_prod
#print axioms rationalTotal
#print axioms rational_numeral
#print axioms rationalBounded
end Concise.FieldModel.Ordered
