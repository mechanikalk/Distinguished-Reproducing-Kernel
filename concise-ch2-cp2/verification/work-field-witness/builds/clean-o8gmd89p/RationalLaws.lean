import RationalRaw

/-! Congruence, ring laws and order for the cross multiplication relation. -/
set_option autoImplicit false
namespace Concise.FieldModel.Rational.Raw
open Diff

theorem ext {x y : Raw} (hn : x.num = y.num) (hd : x.den = y.den) : x = y := by
  cases x
  cases y
  cases hn
  cases hd
  rfl

theorem plusC (x y : Raw) : plus x y = plus y x :=
  ext (addC _ _) (Nat.mul_comm _ _)

theorem timesC (x y : Raw) : times x y = times y x :=
  ext (mulC _ _) (Nat.mul_comm _ _)

theorem timesA (x y z : Raw) : times (times x y) z = times x (times y z) :=
  ext (mulA _ _ _) (N.mul_assoc _ _ _)

theorem plusA (x y z : Raw) : plus (plus x y) z = plus x (plus y z) := by
  apply ext _ (N.mul_assoc _ _ _)
  change (x.num.scale y.den + y.num.scale x.den).scale z.den + z.num.scale (x.den*y.den) =
      x.num.scale (y.den*z.den) + (y.num.scale z.den + z.num.scale y.den).scale x.den
  rw [scale_add, scale_add, scale_scale, scale_scale, scale_scale, scale_scale,
      Nat.mul_comm z.den x.den, Nat.mul_comm y.den x.den, addA]

theorem plus_zero (x : Raw) : plus x zero = x := by
  apply ext _ (Nat.mul_one _)
  change x.num.scale 1 + (ofNat 0).scale x.den = x.num
  rw [scale_one, scale_zero]
  exact Diff.ext rfl rfl

theorem times_one (x : Raw) : times x one = x :=
  ext (mul_one _) (Nat.mul_one _)

theorem plus_opp (x : Raw) : eqv (plus x (opp x)) zero := by
  apply (eqv_zero _).mpr
  exact Nat.add_comm (x.num.a*x.den) (x.num.b*x.den)

theorem one_ne_zero : ¬ eqv one zero :=
  fun h => Nat.ne_of_lt Nat.zero_lt_one ((eqv_zero _).mp h).symm

theorem plus_right {x y : Raw} (h : eqv x y) (u : Raw) :
    eqv (plus x u) (plus y u) := by
  change ((x.num.scale u.den + u.num.scale x.den).scale (y.den*u.den)).bal
      ((y.num.scale u.den + u.num.scale y.den).scale (x.den*u.den))
  rw [scale_add, scale_add, scale_scale, scale_scale, scale_scale, scale_scale,
      N.mul_left_comm u.den y.den, N.mul_left_comm u.den x.den, N.mul_left_comm x.den y.den]
  have k := bal_scale h (u.den*u.den)
  rw [scale_scale, scale_scale] at k
  exact bal_add k (bal_refl _)

theorem plus_congr {x y u v : Raw} (h : eqv x y) (k : eqv u v) :
    eqv (plus x u) (plus y v) := by
  apply trans (plus_right h u)
  rw [plusC y u, plusC y v]
  exact plus_right k y

theorem scale_eqv {x y : Raw} (n : Nat)
    (hn : y.num = x.num.scale n) (hd : y.den = x.den*n) : eqv x y := by
  unfold eqv
  rw [hn, hd, scale_scale, Nat.mul_comm n]
  exact bal_refl _

theorem times_plus (x y z : Raw) :
    eqv (times x (plus y z)) (plus (times x y) (times x z)) := by
  apply scale_eqv x.den
  · change (x.num*y.num).scale (x.den*z.den) + (x.num*z.num).scale (x.den*y.den) =
        (x.num*(y.num.scale z.den + z.num.scale y.den)).scale x.den
    rw [mulD, scale_add, ← scale_mul, ← scale_mul, scale_scale, scale_scale,
        Nat.mul_comm z.den x.den, Nat.mul_comm y.den x.den]
  change x.den*y.den*(x.den*z.den) = x.den*(y.den*z.den)*x.den
  rw [Nat.mul_comm x.den z.den, ← N.mul_assoc, N.mul_assoc x.den y.den z.den]

theorem nn_congr {x y : Raw} (h : eqv x y) (hx : x.num.nn) : y.num.nn :=
  nn_of_scale x.pos (nn_of_bal h (nn_scale hx _))

theorem nn_plus {x y : Raw} (hx : x.num.nn) (hy : y.num.nn) : (plus x y).num.nn :=
  nn_add (nn_scale hx _) (nn_scale hy _)

theorem nn_cancel_plus {x y : Raw} (hx : x.num.nn) (hy : y.num.nn)
    (h : eqv (plus x y) zero) : eqv x zero :=
  (eqv_zero _).mpr (Nat.eq_of_mul_eq_mul_right y.pos
    (nn_cancel (nn_scale hx y.den) (nn_scale hy x.den) ((eqv_zero _).mp h)))

#print axioms plusA
#print axioms timesA
#print axioms plus_congr
#print axioms times_plus
#print axioms nn_cancel_plus
end Concise.FieldModel.Rational.Raw
