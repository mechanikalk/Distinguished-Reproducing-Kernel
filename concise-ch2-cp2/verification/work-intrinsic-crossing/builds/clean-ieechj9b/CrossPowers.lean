import CrossProduct

/- Build subtraction, natural powers and Boolean operations from
   crossing tests. A bit is a point fixed by squaring. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}
open NativeIncidencePlane (Power Bit Both EitherBit)
variable {n : Nat}

def CrossDifference (Q : X → X → Prop) (e f x y z : X) :=
  CrossAdd Q e f y z x

def CrossPower (Q : X → X → Prop) (e f x : X) (n : Nat) (z : X) :=
  Nat.rec (motive := fun _ => X → Prop) (fun a => Radial Q e x ∧ a=e)
    (fun _ prev b => ∃ a, prev a ∧ CrossMul Q e f a x b) n z

def CrossBit (Q : X → X → Prop) (e f x : X) :=
  CrossSquare Q e f x x

def CrossBoth (Q : X → X → Prop) (e f x y z : X) :=
  CrossBit Q e f x ∧ CrossBit Q e f y ∧ CrossMul Q e f x y z

def CrossEitherBit (Q : X → X → Prop) (e f x y z : X) :=
  CrossBit Q e f x ∧ CrossBit Q e f y ∧
    ∃ a b, CrossAdd Q e f x y a ∧ CrossMul Q e f x y b ∧ CrossDifference Q e f a b z

theorem CrossDifference.sound (h : Three Q e f i) (g : CrossDifference Q e f x y z) :
    Difference Q e f x y z := CrossAdd.sound h g

theorem CrossPower.sound (h : Three Q e f i) (g : CrossPower Q e f x n z) :
    Power Q e f x n z := by
  induction n generalizing z with
  | zero => exact g
  | succ _ ih =>
    obtain ⟨a,prev,mul⟩ := g
    exact ⟨a,ih prev,mul.sound h⟩

theorem CrossBit.sound (h : Three Q e f i) (g : CrossBit Q e f x) : Bit Q e x :=
  (h.idempotent_iff x).mp (CrossSquare.sound h g)

theorem CrossBoth.sound (h : Three Q e f i) (g : CrossBoth Q e f x y z) :
    Both Q e f x y z :=
  ⟨g.1.sound h,g.2.1.sound h,g.2.2.sound h⟩

theorem CrossEitherBit.sound (h : Three Q e f i) (g : CrossEitherBit Q e f x y z) :
    EitherBit Q e f x y z := by
  obtain ⟨bx,by',a,b,add,mul,sub⟩ := g
  exact ⟨bx.sound h,by'.sound h,a,b,add.sound h,mul.sound h,sub.sound h⟩

theorem cross_difference_iff (h : Three Q e f i) (sw : Sweep Q e) :
    CrossDifference Q e f x y z ↔ Difference Q e f x y z :=
  cross_add_iff h sw

theorem cross_power_iff (h : Three Q e f i) (sw : Sweep Q e) :
    CrossPower Q e f x n z ↔ Power Q e f x n z := by
  induction n generalizing z with
  | zero => exact Iff.rfl
  | succ _ ih => exact exists_congr fun _ => and_congr ih (cross_mul_iff h sw)

theorem cross_bit_iff (h : Three Q e f i) (sw : Sweep Q e) :
    CrossBit Q e f x ↔ Bit Q e x :=
  (cross_square_iff h sw).trans (h.idempotent_iff x)

theorem cross_both_iff (h : Three Q e f i) (sw : Sweep Q e) :
    CrossBoth Q e f x y z ↔ Both Q e f x y z :=
  and_congr (cross_bit_iff h sw) (and_congr (cross_bit_iff h sw) (cross_mul_iff h sw))

theorem cross_either_bit_iff (h : Three Q e f i) (sw : Sweep Q e) :
    CrossEitherBit Q e f x y z ↔ EitherBit Q e f x y z :=
  and_congr (cross_bit_iff h sw) (and_congr (cross_bit_iff h sw)
    (exists_congr fun _ => exists_congr fun _ => and_congr (cross_add_iff h sw)
      (and_congr (cross_mul_iff h sw) (cross_difference_iff h sw))))

#print axioms CrossDifference
#print axioms CrossPower
#print axioms CrossBit
#print axioms CrossBoth
#print axioms CrossEitherBit
#print axioms CrossDifference.sound
#print axioms CrossPower.sound
#print axioms CrossBit.sound
#print axioms CrossBoth.sound
#print axioms CrossEitherBit.sound
#print axioms cross_difference_iff
#print axioms cross_power_iff
#print axioms cross_bit_iff
#print axioms cross_both_iff
#print axioms cross_either_bit_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
