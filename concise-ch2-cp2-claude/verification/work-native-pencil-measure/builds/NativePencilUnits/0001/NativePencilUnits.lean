import NativePencilTruth
import NativePencilTotal
import NativePencilLaws

/-! The inverse graph is exactly multiplication to the unit. The graph of subtraction is addition with two slots exchanged. -/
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

def DrawIdentities (L : X → X → X → Prop) (e o : X) :=
  e≠o ∧ (∀ a, TableOne L a ↔ a=e) ∧ (∀ a, TableCentre L a ↔ a=o) ∧
  DrawValues L o ∧ DrawValues L e ∧
  (∀ x y, DrawReciprocal L x y ↔ DrawRead L DrawMultiply x y e) ∧
  (∀ x y z, DrawRead L DrawSubtract x y z ↔ DrawRead L DrawAdd y z x) ∧
  ∀ x, DrawTest L x ↔ x=o ∨ x=e

theorem draw_identities (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) :
    DrawIdentities L e o := by
  have h := pencil_detect d v
  have p := d.1.geometry.spine
  refine ⟨fun k => p.unit (k.symm ▸ p.origin),h.unit,h.zero,(draw_axis d v o).mpr (zero_axis p.origin),
    (draw_axis d v e).mpr (.inl rfl),?_,fun _ _ _ => Iff.rfl,draw_test d v⟩
  intro x y
  refine Iff.trans ?_ (draw_at_marks h.unit h.zero DrawMultiply x y e).symm
  constructor
  · rintro ⟨u,w,j,k,t⟩
    obtain rfl := (h.unit u).mp j
    obtain rfl := (h.zero w).mp k
    exact t
  exact fun t => ⟨e,o,(h.unit e).mpr rfl,(h.zero o).mpr rfl,t⟩

def DrawTruth (L : X → X → X → Prop) (e o : X) :=
  ∀ z,
    ((DrawRead L DrawBoth o o z ↔ z=o) ∧ (DrawRead L DrawEither o o z ↔ z=o)) ∧
    ((DrawRead L DrawBoth o e z ↔ z=o) ∧ (DrawRead L DrawEither o e z ↔ z=e)) ∧
    ((DrawRead L DrawBoth e o z ↔ z=o) ∧ (DrawRead L DrawEither e o z ↔ z=e)) ∧
    ((DrawRead L DrawBoth e e z ↔ z=e) ∧ (DrawRead L DrawEither e e z ↔ z=e))

def TableDrawings (L : X → X → X → Prop) :=
  DrawLaws L ∧ DrawTotal L ∧ ∃ e o, DrawIdentities L e o ∧ DrawTruth L e o

theorem table_drawings (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) :
    TableDrawings L :=
  ⟨draw_laws d v,draw_total d v,e,o,draw_identities d v,draw_truth d v⟩

#print axioms DrawIdentities
#print axioms draw_identities
#print axioms DrawTruth
#print axioms TableDrawings
#print axioms table_drawings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
