import SixOrbit
import EscapeCone

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open Rational Escape

theorem fraction_raw (x : Raw) :
    stageNum Rational.Q x.den * pack x =
      stageNum Rational.Q x.num.a + -(stageNum Rational.Q x.num.b) := by
  rw [rational_num,rational_num,rational_num]
  change times (pack _) (pack x) = plus (pack _) (neg (pack _))
  rw [times_pack,neg_pack,plus_pack]
  apply (pack_eq _ _).mpr
  change (x.den*x.num.a + 0*x.num.b)*1 + (0*1 + x.num.b*1)*(1*x.den) =
    (x.den*x.num.b + 0*x.num.a)*1 + (x.num.a*1 + 0*1)*(1*x.den)
  rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.add_zero,Nat.add_zero,
    Nat.zero_add,Nat.one_mul,Nat.mul_one,Nat.mul_one,Nat.mul_one,Nat.mul_one,
    Nat.mul_comm x.den,Nat.mul_comm x.den,Nat.add_comm]

theorem fraction (x : Rational.Q) : ∃ a b d : Nat, 0<d ∧
    Escape.stageNum Rational.Q d*x = Escape.stageNum Rational.Q a + -(Escape.stageNum Rational.Q b) := by
  obtain ⟨y,rfl⟩ : ∃ y, pack y = x := ⟨_,pack_unpack x⟩
  exact ⟨_,_,_,y.pos,fraction_raw y⟩

#print axioms fraction_raw
#print axioms fraction
end Concise.FieldModel.PhaseGrowth
