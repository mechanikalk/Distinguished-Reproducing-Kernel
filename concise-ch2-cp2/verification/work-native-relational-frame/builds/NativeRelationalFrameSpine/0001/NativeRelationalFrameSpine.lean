import NativeRelationalFrameSeparation

/-! Simultaneous changes of the two indices preserve a common neighbor. Recover the pencil, the local incidence conditions and the spine before using an arithmetic comparison. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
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

variable (d : Generates K e f o)
include d

theorem Generates.image (h : Action K o M N) (t : M x u) (rx : Radial (KernelEdges K) e x) :
    Radial (KernelEdges K) e u := by
  apply (d.orbit u).mpr
  rcases (d.orbit x).mp rx with z|⟨_,_,j,s⟩
  · exact .inl ((h.origin t).mp z)
  · exact .inr ⟨_,_,j.compose h,x,s,t⟩

theorem Generates.pencil (ra : Radial (KernelEdges K) e a) (na : ¬ Origin (KernelEdges K) a) (x : X) :
    Radial (KernelEdges K) a x ↔ Radial (KernelEdges K) e x := by
  obtain ⟨M,N,h,ma,one⟩ := d.reach a ra na
  obtain ⟨b,mx⟩ := h.rows.onto x
  constructor
  · rintro (eq|away)
    · exact eq ▸ ra
    · apply d.image h mx
      right
      rintro ⟨y,l,r⟩
      obtain ⟨_,ny⟩ := h.cols.total y
      exact away ⟨_,(h.edge ma ny).mp l,(h.edge mx ny).mp r⟩
  · intro rx
    rcases d.image h.reverse (x:=x) (u:=b) mx rx with eq|away
    · obtain rfl := eq
      exact .inl (one _ mx)
    · right
      rintro ⟨y,l,r⟩
      obtain ⟨_,ny⟩ := h.cols.onto y
      exact away ⟨_,(h.edge ma ny).mpr l,(h.edge mx ny).mpr r⟩

theorem Generates.local : LocalSpine (KernelEdges K) e f o := by
  refine ⟨d.origin,?_,d.unit,d.low,d.pencil,fun _ => d.symm _ _,d.exchange,
    d.2.2.2.2.2.2.1,d.slide,?_⟩
  · intro x hx
    exact (d.unique (zero_axis d.origin) (x:=x) (fun t =>
      ⟨fun j => (d.origin t j).elim,fun j => (hx t j).elim⟩)).symm
  · intro x
    obtain ⟨a,ra,s⟩ := d.read x
    rcases d.access ra with rfl|⟨_,_,m,t⟩
    · exact .inl s
    · exact .inr ⟨_,_,m.rows,m.left,t,s⟩

theorem Generates.spine : Spine (KernelEdges K) e f o := d.local.spine

#print axioms Generates.image
#print axioms Generates.pencil
#print axioms Generates.local
#print axioms Generates.spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
