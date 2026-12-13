import NativePencilMeasure

/-! The measuring table is the only input to each drawing. Locate the two marks internally, then act on the incidence detected by cuts. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def DrawRead (L : X → X → X → Prop) (C : (X → X → Prop) → X → X → X → X → X → Prop)
    (x y z : X) :=
  ∃ a b, TableOne L a ∧ TableCentre L b ∧ C (Detected L) a b x y z

def DrawReciprocal (L : X → X → X → Prop) (x y : X) :=
  ∃ a b, TableOne L a ∧ TableCentre L b ∧ DrawMultiply (Detected L) a b x y a

def DrawTest (L : X → X → X → Prop) (x : X) :=
  ∃ a b, TableOne L a ∧ TableCentre L b ∧ DrawBit (Detected L) a b x

def DrawValues (L : X → X → X → Prop) (x : X) :=
  ∃ a, TableOne L a ∧ Radial (Detected L) a x

variable (d0 : DualTests Q e f o) (v0 : PencilMeasure Q e f o L)
include d0 v0

theorem draw_read {C : (X → X → Prop) → X → X → X → X → X → Prop}
    {op : (X → X → Prop) → X → X → X → X → Prop}
    (bridge : Agree (C (Detected L) e o) (op (Detected L) e)) :
    Agree (DrawRead L C) (ReadAntipode L op) := by
  have g := pencil_detect d0 v0
  intro x y z
  constructor
  · rintro ⟨a,b,h,k,l⟩
    obtain rfl := (g.unit a).mp h
    obtain rfl := (g.zero b).mp k
    exact ⟨_,h,(bridge x y z).mp l⟩
  rintro ⟨a,h,l⟩
  obtain rfl := (g.unit a).mp h
  exact ⟨a,o,h,(g.zero o).mpr rfl,(bridge x y z).mpr l⟩

theorem draw_reciprocal (x y : X) : DrawReciprocal L x y ↔ InvertAntipode L x y := by
  have g := pencil_detect d0 v0
  have eq := drawn_multiply (pencil_reading d0 v0)
  constructor
  · rintro ⟨a,b,h,k,l⟩
    obtain rfl := (g.unit a).mp h
    obtain rfl := (g.zero b).mp k
    exact ⟨_,h,(eq x y _).mp l⟩
  rintro ⟨a,h,l⟩
  obtain rfl := (g.unit a).mp h
  exact ⟨a,o,h,(g.zero o).mpr rfl,(eq x y a).mpr l⟩

theorem draw_test (x : X) : DrawTest L x ↔ x=o ∨ x=e := by
  have g := pencil_detect d0 v0
  have p := pencil_reading d0 v0
  have eq := (drawn_bit p x).trans ((motion_bit p x).symm.trans (motion_bit_cases p x))
  constructor
  · rintro ⟨a,b,h,k,l⟩
    obtain rfl := (g.unit a).mp h
    obtain rfl := (g.zero b).mp k
    exact eq.mp l
  exact fun v => ⟨e,o,(g.unit e).mpr rfl,(g.zero o).mpr rfl,eq.mpr v⟩

#print axioms DrawRead
#print axioms DrawReciprocal
#print axioms DrawTest
#print axioms DrawValues
#print axioms draw_read
#print axioms draw_reciprocal
#print axioms draw_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
