import NativeRayValue
import NativeRayChange

/-! At a vertex, the two displacements determine the spread and overlap.
    The measurements are independent of the representatives of the displacement rows. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z u v s t a b : X}

def VertexReading (Q : X → X → Prop) (e x y z s t : X) :=
  ∃ u v, IntrinsicSum Q x u y ∧ IntrinsicSum Q x v z ∧ RayReading Q e u v s t

variable (p : Spine Q e f o) (c : Abelian Q e f)
include p

theorem vertex_domain (x y z : X) :
    (∃ s t, VertexReading Q e x y z s t) ↔ ¬ SameRow Q x y ∧ ¬ SameRow Q x z := by
  constructor
  · rintro ⟨_,_,_,_,xy,xz,r⟩
    obtain ⟨nu,nv⟩ := ray_live p r
    exact ⟨(projection_distinct p xy).mpr nu,(projection_distinct p xz).mpr nv⟩
  rintro ⟨ny,nz⟩
  obtain ⟨_,xy⟩ := gap_displace p y x
  obtain ⟨_,xz⟩ := gap_displace p z x
  obtain ⟨_,_,r⟩ := ray_total p ((projection_distinct p xy).mp ny)
    ((projection_distinct p xz).mp nz)
  exact ⟨_,_,_,_,xy,xz,r⟩

include c
theorem vertex_read (xy : IntrinsicSum Q x u y) (xz : IntrinsicSum Q x v z) :
    VertexReading Q e x y z s t ↔ RayReading Q e u v s t := by
  refine ⟨?_,fun r => ⟨_,_,xy,xz,r⟩⟩
  rintro ⟨_,_,ay,bz,r⟩
  have law := sum_laws p
  obtain ⟨na,nb⟩ := ray_live p r
  have nu := (projection_distinct p xy).mp ((projection_distinct p ay).mpr na)
  have nv := (projection_distinct p xz).mp ((projection_distinct p bz).mpr nb)
  have first := ray_change p c r nu ⟨_,.inl rfl,law.cancel ay xy (fun _ => Iff.rfl)⟩
  exact ray_flip p c (ray_change p c (ray_flip p c first) nv
    ⟨_,.inl rfl,law.cancel bz xz (fun _ => Iff.rfl)⟩)

theorem vertex_single (r : VertexReading Q e x y z s t) (h : VertexReading Q e x y z a b) :
    s=a ∧ t=b := by
  obtain ⟨_,_,xy,xz,g⟩ := r
  exact ray_single p g ((vertex_read p c xy xz).mp h)

theorem vertex_origin (y z s t : X) :
    VertexReading Q e o y z s t ↔ RayReading Q e y z s t :=
  vertex_read p c ((sum_laws p).reversible.zero p.origin y).1
    ((sum_laws p).reversible.zero p.origin z).1

#print axioms VertexReading
#print axioms vertex_domain
#print axioms vertex_read
#print axioms vertex_single
#print axioms vertex_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
