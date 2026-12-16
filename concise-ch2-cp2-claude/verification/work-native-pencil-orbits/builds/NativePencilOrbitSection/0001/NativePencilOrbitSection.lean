import NativePencilOrbitRay

/-! An origin-fixing parallel map acts on every comparison class. Two such maps send a live ray to any requested first reading. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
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

theorem Spine.slice (nz : ¬ Same Q e o z) (rt : Radial Q e t) :
    ∃ u, Radial Q z u ∧ Same Q e t u := by
  rcases p.split rt with h|nt
  · obtain rfl := p.pin h
    exact ⟨_,zero_axis p.origin,ident⟩
  obtain ⟨a,ra,az⟩ := p.read z
  have na : ¬ Origin Q a := by
    intro h
    obtain rfl := p.pin h
    exact nz az
  obtain ⟨_,m,mo,ma⟩ := p.normalize ra na
  obtain ⟨_,n,no,nt'⟩ := p.normalize rt nt
  obtain ⟨x,mx⟩ := m.onto z
  obtain ⟨w,nw⟩ := n.total x
  have tw := (n.compare p.unit nt' nw).mp ((m.compare p.unit ma mx).mpr az)
  have nZ : ¬ Origin Q z := by
    intro h
    obtain rfl := p.pin h
    exact nz ident
  obtain ⟨_,nk,s⟩ := p.perp z
  obtain ⟨_,r,rows⟩ := p.common_silent nk nZ s
    ((n.compare nk no nw).mp ((m.compare nk mo mx).mpr s))
  exact ⟨_,r,link tw (fun t _ => (rows t).symm)⟩

theorem Spine.slice_unique (nz : ¬ Same Q e o z) (row : SameRow Q z x)
    (r : Radial Q z u) (s : Radial Q x v) (uv : Same Q e u v) : SameRow Q u v := by
  obtain ⟨k,nk,a⟩ := p.perp z
  have ne : ¬ Aligned Q k e := fun g => nz ((p.aligned_probe nk p.unit g _ _).mp a)
  have nZ : ¬ Origin Q z := by
    intro h
    obtain rfl := p.pin h
    exact nz ident
  have nX : ¬ Origin Q x := fun h => nZ fun t hit => h _ ((row t).mp hit)
  have b := link a (show Same Q k z x from fun t _ => row t)
  exact p.separates nk p.unit ne
    (link (flip (p.on_ray nk nZ a r)) (p.on_ray nk nX b s)) uv

theorem Spine.diag_point (rb : Radial Q e b) :
    ∃ k w, Corner Q e f k ∧ Radial Q k w ∧ Same Q e b w := by
  obtain ⟨_,ck⟩ := p.corner
  obtain ⟨_,r,s⟩ := p.slice (fun u => p.live (link u (flip ck.1))) rb
  exact ⟨_,_,ck,r,s⟩

#print axioms Spine.slice
#print axioms Spine.slice_unique
#print axioms Spine.diag_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
