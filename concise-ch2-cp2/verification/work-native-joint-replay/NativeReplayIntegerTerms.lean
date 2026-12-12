import NativeReplayInteger

/-! Integer expressions as incidence diagrams. The Draw, Equal and
Less predicates use only the syntax and point operations. Their
external integer interpretation is used to prove correctness. -/
set_option genInjectivity false
set_option maxHeartbeats 1400000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Numeral ChartMap Plus Opposite Difference Times)
variable {X : Type} {Q : X → X → Prop}

inductive IntegerTerm where
  | lit (z : Int)
  | nat (n : Nat)
  | one
  | neg (u : IntegerTerm)
  | add (u v : IntegerTerm)
  | mul (u v : IntegerTerm)
  | sub (u v : IntegerTerm)

namespace IntegerTerm

def denominator (c : GaussianCode) : IntegerTerm := .add (.nat c.den) .one

def Draw (Q : X → X → Prop) (e f : X) : IntegerTerm → X → Prop
  | .lit a, x => IntegerReading Q e f a x
  | .nat n, x => Numeral Q e f n x
  | .one, x => x=e
  | .neg u, x => ∃ y, Draw Q e f u y ∧ Opposite Q e f y x
  | .add u v, x => ∃ y, Draw Q e f u y ∧ ∃ z, Draw Q e f v z ∧ Plus Q e f y z x
  | .mul u v, x => ∃ y, Draw Q e f u y ∧ ∃ z, Draw Q e f v z ∧ Times Q e f y z x
  | .sub u v, x => ∃ y, Draw Q e f u y ∧ ∃ z, Draw Q e f v z ∧ Difference Q e f y z x

def Equal (Q : X → X → Prop) (e f : X) (u v : IntegerTerm) :=
  ∃ x, Draw Q e f u x ∧ Draw Q e f v x

def Less (Q : X → X → Prop) (e f : X) (u v : IntegerTerm) :=
  ∃ x, Draw Q e f u x ∧ ∃ y, Draw Q e f v y ∧ PointLT Q e f x y

def value : IntegerTerm → Int
  | .lit a => a
  | .nat n => n
  | .one => 1
  | .neg u => -u.value
  | .add u v => u.value+v.value
  | .mul u v => u.value*v.value
  | .sub u v => u.value-v.value

theorem value_denominator (c : GaussianCode) : (denominator c).value=c.D := rfl

variable (C : ChartMap Q)

theorem draw_iff (t : IntegerTerm) (x : X) :
    Draw Q C.E C.F t x ↔ x=intPoint C t.value := by
  induction t generalizing x with
  | lit a => exact integer_iff C a x
  | nat n => exact C.numeral n x
  | one => exact Iff.rfl
  | neg u ih =>
    simp only [Draw,ih,exists_eq_left,int_opposite,value]
  | add u v ih jh =>
    simp only [Draw,ih,jh,exists_eq_left,int_plus,value]
  | mul u v ih jh =>
    simp only [Draw,ih,jh,exists_eq_left,int_times,value]
  | sub u v ih jh =>
    simp only [Draw,ih,jh,exists_eq_left,int_difference,value]

theorem draw_unique (t : IntegerTerm) :
    ∃ x, Draw Q C.E C.F t x ∧ ∀ y, Draw Q C.E C.F t y → y=x :=
  ⟨_,(draw_iff C t _).mpr rfl,fun y => (draw_iff C t y).mp⟩

theorem equal_iff (u v : IntegerTerm) : Equal Q C.E C.F u v ↔ u.value=v.value := by
  simp only [Equal,draw_iff,exists_eq_left,intPoint_eq]

theorem less_iff (u v : IntegerTerm) : Less Q C.E C.F u v ↔ u.value<v.value := by
  simp only [Less,draw_iff,exists_eq_left,point_lt_iff]

#print axioms denominator
#print axioms Draw
#print axioms Equal
#print axioms Less
#print axioms draw_iff
#print axioms equal_iff
#print axioms less_iff
end IntegerTerm
end Concise.NativeIncidenceDiagram
