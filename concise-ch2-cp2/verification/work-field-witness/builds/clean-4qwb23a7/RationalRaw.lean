import RationalDiff

/-! Fractions with a positive denominator and the cross multiplication test. -/
set_option autoImplicit false
set_option genInjectivity false
namespace Concise.FieldModel.Rational

structure Raw where
  num : Diff
  den : Nat
  pos : 0 < den

namespace Raw
open Diff

def eqv (x y : Raw) := (x.num.scale y.den).bal (y.num.scale x.den)
def plus (x y : Raw) : Raw :=
  ⟨x.num.scale y.den + y.num.scale x.den, x.den*y.den, Nat.mul_pos x.pos y.pos⟩
def times (x y : Raw) : Raw := ⟨x.num*y.num, x.den*y.den, Nat.mul_pos x.pos y.pos⟩
def opp (x : Raw) : Raw := ⟨-x.num, x.den, x.pos⟩
def zero : Raw := ⟨ofNat 0,1,Nat.zero_lt_one⟩
def one : Raw := ⟨ofNat 1,1,Nat.zero_lt_one⟩

theorem eqv_zero (x : Raw) : eqv x zero ↔ x.num.a = x.num.b := by
  change (x.num.scale 1).bal ((ofNat 0).scale x.den) ↔ _
  rw [scale_one, scale_zero]
  exact bal_zero_iff _

theorem refl (x : Raw) : eqv x x := bal_refl _

theorem symm {x y : Raw} (h : eqv x y) : eqv y x := bal_symm h

theorem trans {x y z : Raw} (h : eqv x y) (k : eqv y z) : eqv x z := by
  have p := bal_scale h z.den
  have q := bal_scale k x.den
  apply cancel_scale y.pos
  rw [scale_scale, scale_scale, Nat.mul_comm y.den] at p
  rw [scale_scale, scale_scale, Nat.mul_comm z.den, Nat.mul_comm y.den] at q
  rw [scale_scale, scale_scale]
  exact bal_trans p q

theorem times_congr {x y u v : Raw} (h : eqv x y) (k : eqv u v) :
    eqv (times x u) (times y v) := by
  change ((x.num*u.num).scale (y.den*v.den)).bal ((y.num*v.num).scale (x.den*u.den))
  rw [scale_both, scale_both]
  exact bal_mul h k

theorem opp_congr {x y : Raw} (h : eqv x y) : eqv (opp x) (opp y) := bal_neg h

#print axioms eqv_zero
#print axioms refl
#print axioms symm
#print axioms trans
#print axioms times_congr
#print axioms opp_congr
end Raw
end Concise.FieldModel.Rational
