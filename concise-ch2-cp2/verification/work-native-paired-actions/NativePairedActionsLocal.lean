import NativePairedActionsPencil

/-! An axial observation can be transported to a radial representative using the paired orbit and a single incident pair. This supplies the missing projection, pencil orbit and transverse implication. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (d : Frame K e f o)
include d


theorem Frame.read (x : X) :
    ∃ a, Radial (KernelEdges K) e a ∧ Same (KernelEdges K) e a x := by
  rcases d.observe x with s|⟨b,rb,hit⟩
  · exact ⟨_,zero_axis d.origin,s⟩
  · obtain ⟨M,N,h,mb⟩ := d.member rb (fun z => z _ (d.turn hit))
    obtain ⟨a,ra,l⟩ := d.meeting
    obtain ⟨_,na⟩ := h.cols.total a
    have n := d.swap M N h
    exact ⟨_,d.image n na ra,d.same rb ((n.edge na mb).mp l) hit⟩

theorem Frame.low (x : X) : Radial (KernelEdges K) e x ↔ Same (KernelEdges K) f o x := by
  refine ⟨d.bottom,fun hx => ?_⟩
  obtain ⟨_,r,s⟩ := d.read x
  exact d.distinguish _ x r hx s ▸ r

theorem Frame.pencilOrbit : PencilOrbit (KernelEdges K) e o := by
  intro x
  obtain ⟨a,ra,s⟩ := d.read x
  rcases (d.orbit _).mp ra with z|⟨_,_,h,t⟩
  · exact .inl (d.pin z ▸ s)
  · exact .inr ⟨_,_,h.rows,h.left,t,s⟩

theorem Frame.localSpine : LocalSpine (KernelEdges K) e f o := by
  refine ⟨d.origin,d.pin,d.unit,d.low,d.pencil,d.reverse,d.exchange,?_,d.slide,d.pencilOrbit⟩
  intro x
  obtain ⟨_,_,h,u,r,t⟩ := d.along.2 x
  exact ⟨_,_,h.bridge,u,r,t⟩

theorem Frame.spine : Spine (KernelEdges K) e f o := d.localSpine.spine

theorem Frame.scalars : Scalars (KernelEdges K) e f o := Polar.scalars d.spine

#print axioms Frame.read
#print axioms Frame.low
#print axioms Frame.pencilOrbit
#print axioms Frame.localSpine
#print axioms Frame.spine
#print axioms Frame.scalars
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
