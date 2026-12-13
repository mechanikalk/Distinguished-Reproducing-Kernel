import NativePencilOrbitBase

/-! Every comparison at the first mark can be read at an axial representative. A second origin is excluded only at the pin. -/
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

theorem Spine.upright : ¬ Origin Q f := by
  obtain ⟨_,g,u,_⟩ := p.exchange
  exact fun hz => p.unit ((g.origin u).mpr hz)

theorem Spine.change (ra : Radial Q e a) (na : ¬ Origin Q a) (x y : X) :
    Same Q a x y ↔ Same Q e x y :=
  ⟨fun h t r => h t ((p.pencil ra na t).mpr r),fun h t r => h t ((p.pencil ra na t).mp r)⟩

theorem Spine.read (x : X) : ∃ a, Radial Q e a ∧ Same Q e a x := by
  obtain ⟨_,_,m,mx,u⟩ := p.center x
  obtain ⟨_,mo⟩ := m.onto o
  exact ⟨_,(p.low _).mpr (flip (m.along mo)),(m.compare p.unit mo mx).mpr u⟩

theorem Spine.live : ¬ Same Q e o e := by
  intro silent
  apply p.unit
  intro y hit
  obtain ⟨a,ra,u⟩ := p.read y
  have ae := (u e (.inl rfl)).mpr (p.reverse (.inl rfl) hit)
  exact p.origin a ((silent a ra).mpr (p.reverse ra ae))

theorem Spine.silent (ra : Radial Q e a) (s : Same Q e o a) : a=o := by
  apply p.pin
  intro t hit
  obtain ⟨_,_,m,hz,mo,ma⟩ := p.scale a ra (fun u => u t hit)
  obtain rfl := p.pin hz
  exact p.live ((m.compare p.unit mo ma).mpr s)

theorem Spine.axis_slide (ra : Radial Q e a) : ∃ M, Slide Q f M ∧ M o a := by
  obtain ⟨M,y,m,u,v⟩ := p.center a
  have ry := (p.low y).mpr (link ((p.low a).mp ra) (m.along u))
  obtain rfl := p.silent ry v
  exact ⟨Reverse M,⟨⟨m.onto,m.total,fun n l r => (m.compare n l r).symm⟩,
    fun g => flip (m.along g)⟩,u⟩

#print axioms Spine.upright
#print axioms Spine.change
#print axioms Spine.read
#print axioms Spine.live
#print axioms Spine.silent
#print axioms Spine.axis_slide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
