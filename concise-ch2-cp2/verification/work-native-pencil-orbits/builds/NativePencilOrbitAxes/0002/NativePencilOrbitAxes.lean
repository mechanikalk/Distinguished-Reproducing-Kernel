import NativePencilOrbitMotion

/-! Moving one point to the origin reduces separation to the intersection of the two silent classes. -/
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

theorem Spine.crossing : Crossing Q e f := by
  intro x y
  obtain ⟨_,_,g,gx,u⟩ := p.center x
  obtain ⟨j,gy⟩ := g.total y
  obtain ⟨_,l,m,mv,v⟩ := p.center j
  obtain ⟨_,t⟩ := g.onto l
  exact ⟨_,(g.compare p.unit gx t).mpr (link (flip u) v),link (g.along t)
    (link (flip (m.along mv)) (flip (g.along gy)))⟩

theorem Spine.separate : Generation.Separates Q e f := by
  intro x y a b
  obtain ⟨_,m,h⟩ := p.move x
  obtain ⟨z,g⟩ := m.total y
  have eq := p.silent ((p.low _).mpr ((m.compare p.upright h g).mp b))
    ((m.compare p.unit h g).mp a)
  obtain rfl := eq
  intro k
  have ok (n : ¬ Origin Q k) := (m.compare n h g).mpr ident k (.inl rfl)
  have right (z : X) (hit : Q z k) : ¬ Origin Q k := by
    intro hz
    obtain ⟨_,ra,u⟩ := p.read z
    exact hz _ (p.reverse ra ((u _ (zero_axis hz)).mpr hit))
  exact ⟨fun l => (ok (right _ l)).mp l,fun l => (ok (right _ l)).mpr l⟩

theorem Spine.corner : ∃ k, Corner Q e f k := by
  obtain ⟨_,l,r⟩ := p.crossing e f
  exact ⟨_,l,flip r⟩

theorem Spine.aligned_axis (x : X) : Aligned Q e x ↔ Radial Q e x := by
  constructor
  · rintro ⟨_,r,s⟩
    exact (p.low _).mpr (link ((p.low _).mp r) (fun t _ => s t))
  · exact fun r => ⟨_,r,fun _ => Iff.rfl⟩

theorem Spine.vertical (x : X) : Same Q e o x ↔ Aligned Q f x := by
  obtain ⟨_,d,ef,fe,_⟩ := p.exchange
  have oo := p.bridge_pin d
  constructor
  · intro u
    obtain ⟨a,ax⟩ := d.right x
    obtain ⟨_,az,_,rz⟩ := d.ray ef ((p.low a).mpr (d.flip.same fe oo ax u))
    exact ⟨_,rz,d.same_row az ax⟩
  · rintro ⟨_,r,s⟩
    obtain ⟨_,uz,_,ru⟩ := d.flip.ray ef r
    exact link (d.same fe oo uz ((p.low _).mp ru)) (fun t _ => s t)

theorem Spine.high : Same Q e o f := (p.vertical f).mpr ⟨f,.inl rfl,fun _ => Iff.rfl⟩

#print axioms Spine.crossing
#print axioms Spine.separate
#print axioms Spine.corner
#print axioms Spine.aligned_axis
#print axioms Spine.vertical
#print axioms Spine.high
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
