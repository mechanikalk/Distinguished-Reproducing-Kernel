import NativePolarTransportLiftArea

/-! A surjective representation preserves which labels occur, which are missing from a row, and which occur on the diagonal. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable {Y : Type} {π : Y → X} {i j k : Y}

def Table (A : X → X → X → Prop) (π : Y → X) (u v w : Y) := A (π u) (π v) (π w)

variable (l : Lift Q e π)
include l

theorem Lift.missing : Flow.Missing (Table A π) i ↔ Flow.Missing A (π i) :=
  and_congr (l.witness fun _ => l.witness fun _ => Iff.rfl)
    (l.witness fun _ => l.every fun _ => Iff.rfl)

theorem Lift.contact : Flow.Contact (Table A π) i j ↔ Flow.Contact A (π i) (π j) :=
  l.witness fun _ => and_congr Iff.rfl l.missing

theorem Lift.diagonal : Flow.Diagonal (Table A π) i ↔ Flow.Diagonal A (π i) :=
  l.witness fun _ => Iff.rfl

theorem Lift.unit_mark : Flow.UnitMark (Table A π) i ↔ Flow.UnitMark A (π i) :=
  and_congr (or_congr l.diagonal l.missing) (not_congr (l.every fun _ => not_congr l.contact))

theorem Lift.decode (mark : π i=e) (eq : Equivalent (Pull Q π) (Flow.Contact (Table A π)))
    (unit : ∀ u, Flow.UnitMark (Table A π) u ↔ u=i) :
    Equivalent Q (Flow.Contact A) ∧ (∀ x, Flow.UnitMark A x ↔ x=e) := by
  constructor
  · intro x y
    obtain ⟨_,rfl⟩ := l.onto x
    obtain ⟨_,rfl⟩ := l.onto y
    exact (eq _ _).trans l.contact
  · intro x
    obtain ⟨u,rfl⟩ := l.onto x
    exact l.unit_mark.symm.trans ((unit u).trans
      ⟨fun h => h.symm ▸ mark,fun g => l.single (.inl g.symm) (g.trans mark.symm)⟩)

#print axioms Table
#print axioms Lift.missing
#print axioms Lift.contact
#print axioms Lift.diagonal
#print axioms Lift.unit_mark
#print axioms Lift.decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
