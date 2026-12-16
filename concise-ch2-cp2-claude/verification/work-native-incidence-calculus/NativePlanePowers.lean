import NativePlaneArithmetic

/-! Natural powers and Boolean gates on the marked radial line.
The graphs require only incidence, the two marks and recursion on the exponent. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidencePlane
open NativeCompletedScalarAlgebra
variable {X : Type}

def Power (P : X → X → Prop) (e f a : X) (n : Nat) (z : X) : Prop :=
  match n with
  | 0 => Radial P e a ∧ z=e
  | n+1 => ∃ w, Power P e f a n w ∧ Times P e f w a z

def Bit (P : X → X → Prop) (e a : X) : Prop := Origin P a ∨ a=e

def Both (P : X → X → Prop) (e f a b z : X) : Prop :=
  Bit P e a ∧ Bit P e b ∧ Times P e f a b z

def EitherBit (P : X → X → Prop) (e f a b z : X) : Prop :=
  Bit P e a ∧ Bit P e b ∧ ∃ s p, Plus P e f a b s ∧ Times P e f a b p ∧ Difference P e f s p z

namespace ChartMap
variable {P : X → X → Prop} (C : ChartMap P)

theorem power (a : Scalar) (n : Nat) (z : X) :
    Power P C.E C.F (C.axisPoint a) n z ↔ z=C.axisPoint (a^n) := by
  induction n generalizing z with
  | zero =>
    rw [Power]
    exact and_iff_right (C.on_axis a)
  | succ n ih =>
    rw [Power]
    constructor
    · rintro ⟨w,hw,ht⟩
      rw [(ih _).mp hw] at ht
      exact (C.times _ _ _).mp ht
    · rintro rfl
      exact ⟨_,(ih _).mpr rfl,(C.times _ _ _).mpr rfl⟩

def bitPoint (b : Bool) := C.axisPoint (if b then 1 else 0)

theorem bit (z : X) : Bit P C.E z ↔ ∃ b, z=C.bitPoint b := by
  rw [Bit,C.origin]
  constructor
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨b,h⟩
    cases b
    · exact .inl h
    · exact .inr h

theorem bitPoint_eq (a b : Bool) : C.bitPoint a=C.bitPoint b ↔ a=b := by
  rw [bitPoint,bitPoint,C.axis_eq]
  cases a <;> cases b <;> simp only [if_true,if_false,Bool.false_eq_true] <;>
    grind only [zero_ne_one]

theorem both (a b : Bool) (z : X) :
    Both P C.E C.F (C.bitPoint a) (C.bitPoint b) z ↔ z=C.bitPoint (a && b) := by
  rw [Both,and_iff_right ((C.bit _).mpr ⟨a,rfl⟩),and_iff_right ((C.bit _).mpr ⟨b,rfl⟩),
    bitPoint,bitPoint,C.times,bitPoint]
  have h : ((if a then 1 else 0) * (if b then 1 else 0) : Scalar) =
      (if a && b then 1 else 0) := by
    cases a <;> cases b <;> simp <;> grind only
  rw [h]

theorem eitherBit (a b : Bool) (z : X) :
    EitherBit P C.E C.F (C.bitPoint a) (C.bitPoint b) z ↔ z=C.bitPoint (a || b) := by
  rw [EitherBit,and_iff_right ((C.bit _).mpr ⟨a,rfl⟩),and_iff_right ((C.bit _).mpr ⟨b,rfl⟩)]
  have h : ((if a then 1 else 0) + (if b then 1 else 0) -
      (if a then 1 else 0) * (if b then 1 else 0) : Scalar) = (if a || b then 1 else 0) := by
    cases a <;> cases b <;> simp <;> grind only
  unfold bitPoint
  rw [← h]
  constructor
  · rintro ⟨s,p,hs,hp,hd⟩
    rw [(C.plus _ _ _).mp hs,(C.times _ _ _).mp hp] at hd
    exact (C.difference _ _ _).mp hd
  · rintro rfl
    exact ⟨_,_,(C.plus _ _ _).mpr rfl,(C.times _ _ _).mpr rfl,(C.difference _ _ _).mpr rfl⟩

end ChartMap
end Concise.NativeIncidencePlane
