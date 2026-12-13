import NativeTableResponseTrace
import NativeTableResponseAxial

/-! A label-preserving correspondence takes a silent column to the axis. This makes the reference area equal to the unit on every silent pair. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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

theorem site_spine (h : Site (KernelEdges K) e f o K) : Spine (KernelEdges K) e f o := by
  obtain ⟨m,n,s,⟨_,d,u,v,test⟩,reach⟩ := h
  refine m.spine ⟨_,d.bridge,u,v,fun k r => test _ _ k r⟩ ?_ n s
  intro x
  obtain ⟨_,_,act,rest⟩ := reach x
  exact ⟨_,_,act.bridge,rest⟩

theorem Reproduces.spine (h : Reproduces K e f o) : Spine (KernelEdges K) e f o :=
  site_spine h.1

theorem Reproduces.anchor (h : Reproduces K e f o) : Anchor (KernelEdges K) e :=
  h.2.anchor h.spine (fun _ t => t)

theorem Reproduces.silent (h : Reproduces K e f o) (s : Silent (KernelEdges K) x y)
    (k : K x y z) : z=e := by
  obtain ⟨_,_,m,v,r,_⟩ := h.1.2.2.2.2 y
  obtain ⟨_,u⟩ := m.1 x
  have j := silent_pair h.spine (silent_bridge m.bridge u v s)
  exact (axial_response_iff h.spine r j).mp
    (h.2.2 _ _ z ((m.2.2 u v z).mp k))

theorem Reproduces.flat (h : Reproduces K e f o) : Flat (KernelEdges K) e f := by
  intro x y s
  obtain ⟨z,k⟩ := h.2.1 x y
  exact h.silent s k ▸ h.2.2 x y z k

theorem Reproduces.comm (h : Reproduces K e f o) : Abelian (KernelEdges K) e f :=
  flat_comm h.spine h.flat

#print axioms site_spine
#print axioms Reproduces.spine
#print axioms Reproduces.anchor
#print axioms Reproduces.silent
#print axioms Reproduces.flat
#print axioms Reproduces.comm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
