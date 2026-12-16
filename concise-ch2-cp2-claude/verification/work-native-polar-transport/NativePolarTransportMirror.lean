import NativePolarTransportTurn
import NativePolarTransportLiftGrid
import NativePolarTransportShear

/-! Coordinatewise adjoints now give the full mirror on the represented points. Its definition just exchanges the two representatives. -/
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
variable (p : Spine Q e f o)
include p

theorem flag_spine : Spine (FlagPlane Q e f) (east p) (north p) (center p) :=
  (flag_lift p).spine p rfl rfl rfl

theorem flag_step (a : Anchor Q e) :
    Step (FlagPlane Q e f) (east p) (north p) (center p) :=
  (flag_lift p).step p rfl rfl rfl (p.step_iff.mpr a)

theorem flag_adjoint (x : Flag Q e f) (rx : Radial (FlagPlane Q e f) (east p) x) :
    Adjoint (FlagPlane Q e f) (east p) (north p) x (x.turn p) := by
  have l := flag_lift p
  apply (l.adjoint p (a:=east p) (b:=north p) rfl rfl).mpr
  exact x.matchPoint.axis p (l.radial rx)

theorem flag_contact (a : Anchor Q e) (c : Abelian Q e f) :
    Contact (FlagPlane Q e f) (east p) (north p) := by
  refine ⟨mirrorMap p c,rfl,rfl,?_⟩
  intro x rx nx
  have h := flag_spine p
  obtain ⟨_,_,_,m,fix,u,v,rest⟩ :=
    axial_contact h (h.step_iff.mp (flag_step p a)) (flag_adjoint p x rx) nx
  exact ⟨_,_,_,m,⟨_,h.origin,fix⟩,u,v,rest⟩

theorem flag_drawing (a : Anchor Q e) (c : Abelian Q e f) :
    Drawing (FlagPlane Q e f) (east p) (north p) (center p) := by
  have h := flag_spine p
  exact ⟨h.marks,h.exchange,h.orbits,flag_step p a,flag_contact p a c⟩

theorem flag_abelian (d : Planar (FlagPlane Q e f) (east p) (north p)) :
    Abelian Q e f := by
  intro x y z g
  have l := flag_lift p
  obtain ⟨_,rfl⟩ := l.onto x
  obtain ⟨_,rfl⟩ := l.onto y
  obtain ⟨_,rfl⟩ := l.onto z
  exact (l.times p rfl rfl).mp (abelian_of_planar d ((l.times p rfl rfl).mpr g))

theorem flag_plane_iff (a : Anchor Q e) :
    Planar (FlagPlane Q e f) (east p) (north p) ↔ Central Q e o :=
  ⟨fun d => (central_iff p).mpr (flag_abelian p d),
    fun c => (flag_drawing p a ((central_iff p).mp c)).plane⟩

#print axioms flag_spine
#print axioms flag_step
#print axioms flag_adjoint
#print axioms flag_contact
#print axioms flag_drawing
#print axioms flag_abelian
#print axioms flag_plane_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
