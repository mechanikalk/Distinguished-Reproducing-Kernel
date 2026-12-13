import NativePairedActionsMove

/-! Composition implements the ordered product at every point. Inverses are converses of relations. The unit relation need not be literal equality for redundant representatives. -/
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


theorem Frame.composition (ha : Active (KernelEdges K) e a)
    (_hb : Active (KernelEdges K) e b) (ab : Times (KernelEdges K) e f a b c) (x z : X) :
    Compose (Move K e o b) (Move K e o a) x z ↔ Move K e o c x z := by
  constructor
  · rintro ⟨y,⟨_,_,j,mb,mx⟩,⟨_,_,h,ma,my⟩⟩
    exact ⟨_,_,j.compose h,⟨_,mb,d.spine.parallel_at h.rows h.left ma ab⟩,y,mx,my⟩
  · rintro ⟨_,_,j,mc,mx⟩
    obtain ⟨_,_,h,ma⟩ := d.member ha.1 ha.2
    obtain ⟨y,my⟩ := h.rows.onto z
    have bc := d.spine.parallel_at h.rows h.left ma ab
    exact ⟨y,⟨_,_,j.compose h.reverse,⟨_,mc,bc⟩,z,mx,my⟩,_,_,h,ma,my⟩

theorem Frame.undo (ab : Times (KernelEdges K) e f a b e) (x y : X) :
    Move K e o a x y ↔ Move K e o b y x := by
  have p := d.spine
  have nb : ¬ Origin (KernelEdges K) b := by
    intro z
    obtain rfl := p.pin z
    exact p.unit ((p.incidence.rays.single (p.times_zero_right (product_axes ab).1) ab) ▸ p.origin)
  obtain ⟨_,_,_,ba,_,one⟩ := p.two_sided_inverse (product_axes ab).2 nb
  obtain rfl := one _ (.inr ab)
  constructor
  · rintro ⟨_,_,h,ma,mx⟩
    exact ⟨_,_,h.reverse,p.parallel_at h.rows h.left ma ab,mx⟩
  · rintro ⟨_,_,h,mb,my⟩
    exact ⟨_,_,h.reverse,p.parallel_at h.rows h.left mb ba,my⟩

theorem Frame.faithful (ha : Active (KernelEdges K) e a) (hb : Active (KernelEdges K) e b)
    (g : Equivalent (Move K e o a) (Move K e o b)) : a=b :=
  d.spine.incidence.rays.single ((d.times hb (.inl rfl)).mp
    ((g e a).mp ((d.times ha (.inl rfl)).mpr (d.spine.unit_right ha.1))))
    (d.spine.unit_right hb.1)

#print axioms Frame.composition
#print axioms Frame.undo
#print axioms Frame.faithful
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
