import NativePencilOrbitSection

/-! The unit pencil reads the first coordinate. Exchange and the diagonal construction give the second one. -/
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

theorem Spine.cover (x : X) : ∃ a b, Grid Q e f a b x := by
  obtain ⟨_,d,ef,_,fix⟩ := p.exchange
  obtain ⟨y,yx⟩ := d.right x
  obtain ⟨_,a,h⟩ := p.read x
  obtain ⟨_,b,g⟩ := p.read y
  obtain ⟨_,_,c,r,s⟩ := p.diag_point b
  exact ⟨_,_,a,b,h,_,_,c,r,s,d.same ef yx (fix c r) (link (flip g) s)⟩

theorem Spine.labels (gx : Grid Q e f a b x) (gy : Grid Q e f a b y) : SameRow Q x y := by
  obtain ⟨_,d,ef,_,fix⟩ := p.exchange
  obtain ⟨_,bv⟩ := d.left b
  exact p.separate (link (flip gx.2.2.1) gy.2.2.1)
    (link (Frame.transfer_high d ef fix gx bv) (flip (Frame.transfer_high d ef fix gy bv)))

theorem Spine.height (gx : Grid Q e f a b x) (gy : Grid Q e f c t y)
    (rows : SameRow Q x y) : b=t := by
  obtain ⟨_,d,ef,_,fix⟩ := p.exchange
  obtain ⟨_,bv⟩ := d.left b
  obtain ⟨_,tw⟩ := d.left t
  have same := link (flip (Frame.transfer_high d ef fix gx bv))
    (link (show Same Q f x y from fun u _ => rows u) (Frame.transfer_high d ef fix gy tw))
  exact p.axis_unique gx.2.1 gy.2.1 (d.flip.same ef bv tw same)

theorem Spine.live_grid (gx : Grid Q e f a b x) (nd : ¬ (Origin Q a ∧ Radial Q f x)) :
    ¬ Same Q e o x := by
  intro u
  have h := p.silent gx.1 (link u (flip gx.2.2.1))
  obtain ⟨_,r,s⟩ := (p.vertical x).mp u
  exact p.thin s fun eq => nd ⟨h.symm ▸ p.origin,eq ▸ r⟩

theorem Spine.projection : Projection Q e f := by
  intro a b z t gz n rt
  have h := p.live_grid gz n
  obtain ⟨u,r,s⟩ := p.slice h rt
  obtain ⟨_,c,gu⟩ := p.cover u
  obtain rfl := p.axis_unique gu.1 rt (link gu.2.2.1 (flip s))
  refine ⟨u,c,gu,swap_radial r,?_⟩
  intro w d v gw gv t'
  exact (p.height gu gv (p.slice_unique h (p.labels gz gw) r (swap_radial t')
    (link (flip s) gv.2.2.1))).symm

#print axioms Spine.cover
#print axioms Spine.labels
#print axioms Spine.height
#print axioms Spine.live_grid
#print axioms Spine.projection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
