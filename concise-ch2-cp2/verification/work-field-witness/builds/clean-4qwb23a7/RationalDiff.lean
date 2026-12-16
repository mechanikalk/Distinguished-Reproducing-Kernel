import RationalNat

/-! A pair represents the formal difference of its two natural components.
    Addition, multiplication and scaling satisfy the semiring laws directly
    on pairs. Only cancellation requires the balance relation. -/
set_option autoImplicit false
set_option genInjectivity false
namespace Concise.FieldModel.Rational

structure Diff where
  a : Nat
  b : Nat

namespace Diff

instance : Add Diff := ⟨fun x y => ⟨x.a+y.a, x.b+y.b⟩⟩
instance : Mul Diff := ⟨fun x y => ⟨x.a*y.a+x.b*y.b, x.a*y.b+x.b*y.a⟩⟩
instance : Neg Diff := ⟨fun x => ⟨x.b,x.a⟩⟩

def scale (x : Diff) (d : Nat) : Diff := ⟨x.a*d,x.b*d⟩
def bal (x y : Diff) : Prop := x.a+y.b = x.b+y.a
def nn (x : Diff) : Prop := x.b ≤ x.a
def ofNat (a : Nat) : Diff := ⟨a,0⟩

theorem ext {x y : Diff} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  cases ha
  cases hb
  rfl

theorem interchange (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c, ← Nat.add_assoc]

theorem addC (x y : Diff) : x+y = y+x :=
  ext (Nat.add_comm _ _) (Nat.add_comm _ _)

theorem addA (x y z : Diff) : x+y+z = x+(y+z) :=
  ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)

theorem mulC (x y : Diff) : x*y = y*x := by
  apply ext
  · change x.a*y.a+x.b*y.b = y.a*x.a+y.b*x.b
    rw [Nat.mul_comm x.a, Nat.mul_comm x.b]
  change x.a*y.b+x.b*y.a = y.a*x.b+y.b*x.a
  rw [Nat.mul_comm x.a, Nat.mul_comm x.b, Nat.add_comm]

theorem assoc_component (a b c d e f : Nat) :
    (a*c+b*d)*e + (a*d+b*c)*f = a*(c*e+d*f)+b*(c*f+d*e) := by
  rw [N.add_mul, N.add_mul, N.mul_assoc, N.mul_assoc b, N.mul_assoc a d,
      N.mul_assoc b c, Nat.mul_add a, Nat.mul_add b, interchange, Nat.add_comm (b*(d*e))]

theorem mulA (x y z : Diff) : x*y*z = x*(y*z) :=
  ext (assoc_component x.a x.b y.a y.b z.a z.b)
      (assoc_component x.a x.b y.a y.b z.b z.a)

theorem distrib_component (a b c d e f : Nat) :
    a*(c+e)+b*(d+f) = a*c+b*d+(a*e+b*f) := by
  rw [Nat.mul_add, Nat.mul_add, interchange]

theorem mulD (x y z : Diff) : x*(y+z) = x*y+x*z :=
  ext (distrib_component x.a x.b y.a y.b z.a z.b)
      (distrib_component x.a x.b y.b y.a z.b z.a)

theorem scale_one (x : Diff) : x.scale 1 = x :=
  ext (Nat.mul_one _) (Nat.mul_one _)

theorem scale_zero (d : Nat) : (ofNat 0).scale d = ofNat 0 :=
  ext (Nat.zero_mul _) (Nat.zero_mul _)

theorem mul_one (x : Diff) : x * ofNat 1 = x := by
  apply ext
  · change x.a*1+x.b*0 = x.a
    rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  change x.a*0+x.b*1 = x.b
  rw [Nat.mul_one, Nat.mul_zero, Nat.zero_add]

theorem scale_scale (x : Diff) (m n : Nat) : (x.scale m).scale n = x.scale (m*n) :=
  ext (N.mul_assoc _ _ _) (N.mul_assoc _ _ _)

theorem scale_add (x y : Diff) (n : Nat) : (x+y).scale n = x.scale n+y.scale n :=
  ext (N.add_mul _ _ _) (N.add_mul _ _ _)

theorem scale_mul (x y : Diff) (n : Nat) : (x*y).scale n = x*y.scale n := by
  apply ext
  · change (x.a*y.a+x.b*y.b)*n = x.a*(y.a*n)+x.b*(y.b*n)
    rw [N.add_mul, N.mul_assoc, N.mul_assoc x.b]
  change (x.a*y.b+x.b*y.a)*n = x.a*(y.b*n)+x.b*(y.a*n)
  rw [N.add_mul, N.mul_assoc, N.mul_assoc x.b]

theorem mul_scale (x y : Diff) (n : Nat) : (x*y).scale n = x.scale n*y := by
  rw [mulC, scale_mul, mulC]

theorem scale_both (x y : Diff) (m n : Nat) :
    (x*y).scale (m*n) = x.scale m * y.scale n := by
  rw [← scale_scale, mul_scale x y, scale_mul]

theorem bal_refl (x : Diff) : x.bal x := Nat.add_comm _ _

theorem bal_symm {x y : Diff} (h : x.bal y) : y.bal x :=
  (Nat.add_comm _ _).trans (h.symm.trans (Nat.add_comm _ _))

theorem bal_trans {x y z : Diff} (h : x.bal y) (k : y.bal z) : x.bal z := by
  unfold bal at *
  apply N.add_right_cancel (a := y.b)
  rw [Nat.add_right_comm, h, Nat.add_assoc, k, ← Nat.add_assoc, Nat.add_right_comm]

theorem bal_neg {x y : Diff} (h : x.bal y) : (-x).bal (-y) := h.symm

theorem bal_add {x y u v : Diff} (h : x.bal y) (k : u.bal v) :
    (x+u).bal (y+v) :=
  (interchange _ _ _ _).trans ((congr (congrArg Nat.add h) k).trans (interchange _ _ _ _))

theorem bal_scale {x y : Diff} (h : x.bal y) (n : Nat) :
    (x.scale n).bal (y.scale n) :=
  (N.add_mul _ _ _).symm.trans ((congrArg (· * n) h).trans (N.add_mul _ _ _))

theorem cancel_scale {x y : Diff} {n : Nat} (hn : 0 < n)
    (h : (x.scale n).bal (y.scale n)) : x.bal y :=
  Nat.eq_of_mul_eq_mul_right hn ((N.add_mul _ _ _).trans (h.trans (N.add_mul _ _ _).symm))

theorem expansion (x y : Diff) : x*y = x.scale y.a + (-x).scale y.b :=
  ext rfl (Nat.add_comm _ _)

theorem bal_right {x y : Diff} (h : x.bal y) (z : Diff) : (x*z).bal (y*z) := by
  rw [expansion, expansion y]
  exact bal_add (bal_scale h _) (bal_scale (bal_neg h) _)

theorem bal_mul {x y u v : Diff} (h : x.bal y) (k : u.bal v) : (x*u).bal (y*v) := by
  apply bal_trans (bal_right h u)
  rw [mulC y, mulC y]
  exact bal_right k y

theorem nn_of_bal {x y : Diff} (h : x.bal y) (hx : x.nn) : y.nn := by
  apply Nat.le_of_not_lt
  intro lt
  have k := Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt x.b) (Nat.add_le_add_right hx y.b)
  exact Nat.ne_of_lt k h.symm

theorem nn_scale {x : Diff} (hx : x.nn) (d : Nat) : (x.scale d).nn :=
  Nat.mul_le_mul_right _ hx

theorem nn_of_scale {x : Diff} {d : Nat} (hd : 0 < d) (h : (x.scale d).nn) : x.nn :=
  Nat.le_of_mul_le_mul_right h hd

theorem nn_add {x y : Diff} (hx : x.nn) (hy : y.nn) : (x+y).nn :=
  Nat.add_le_add hx hy

theorem nn_cancel {x y : Diff} (hx : x.nn) (hy : y.nn) (h : (x+y).a = (x+y).b) :
    x.a = x.b := by
  apply Nat.le_antisymm _ hx
  apply Nat.le_of_not_lt
  intro lt
  have k := Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt y.b) (Nat.add_le_add_left hy x.a)
  exact Nat.ne_of_lt k h.symm

theorem bal_zero_iff (x : Diff) : x.bal (ofNat 0) ↔ x.a = x.b := ⟨id,id⟩

#print axioms mulA
#print axioms mulD
#print axioms scale_both
#print axioms bal_trans
#print axioms bal_mul
#print axioms cancel_scale
#print axioms nn_of_bal
#print axioms nn_cancel
end Diff
end Concise.FieldModel.Rational
