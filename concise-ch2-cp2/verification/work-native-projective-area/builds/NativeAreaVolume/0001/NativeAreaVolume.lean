import NativeAreaBase

/-! The stretch columns share the shift as an outer factor.
In the inner determinant the two products of both coordinates
cancel. The one remaining factor is the shift itself. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction
open NativeIncidenceDiagram (Area Scale Stretch Volume)
open NativeIncidencePlane (Origin Radial Grid Plus Times Difference Pairing)
open PencilMoves (product_axis gram_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z w a b c d u v l k n h s t q : X}
variable (p : ReciprocalPanel Q e f i)
include p

theorem volume_cross (ax : Times Q e f a x u) (by' : Times Q e f b y v)
    (xy : Times Q e f x y z) (ab : Times Q e f a b c)
    (uv : Times Q e f u v w) : Times Q e f c z w := by
  obtain ⟨hb,m,r,pr⟩ := p.toPanel
  have rt := (p.times_iff _ _ _).mpr xy
  have rb := ((p.times_iff _ _ _).mpr by').1
  obtain ⟨_,cx⟩ := m.product_exists r pr (product_axis ab) rt.1
  obtain ⟨_,bu⟩ := m.product_exists r pr rb (product_axis ax)
  obtain ⟨_,cy⟩ := m.product_exists r pr (product_axis cx) rt.2.1
  obtain ⟨_,cz⟩ := m.product_exists r pr (product_axis ab) (product_axis xy)
  have eq := m.mul_assoc r pr hb (p.drawing_comm ab) ax cx bu
  have ub := p.drawing_comm (eq.symm ▸ bu : Times Q e f b u _)
  have first := m.mul_assoc r pr hb cx xy cy cz
  have last := m.mul_assoc r pr hb ub by' cy uv
  exact first.symm.trans last ▸ cz

theorem volume_factor {A B C D r m n : X}
    (au : Times Q e f a u r) (bv : Times Q e f b v t)
    (bu : Times Q e f b u m) (av : Times Q e f a v n)
    (sum : Plus Q e f r t s) (shift : Plus Q e f e s h)
    (er : Plus Q e f e r x) (et : Plus Q e f e t y)
    (hA : Times Q e f h x A) (hB : Times Q e f h m B)
    (hC : Times Q e f h n C) (hD : Times Q e f h y D)
    (diag : Times Q e f A D l) (off : Times Q e f B C k) :
    Difference Q e f l k z ↔ Cube Q e h z := by
  obtain ⟨hb,g,re,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := re.origin
  obtain ⟨_,xy⟩ := g.product_exists re pr er.1 et.1
  obtain ⟨_,mn⟩ := g.product_exists re pr (product_axis bu) (product_axis av)
  have rt := volume_cross p (p.drawing_comm bu) av bv (p.drawing_comm au) mn
  have inside := Direction.Gap.expand p er et sum rt xy shift
  obtain ⟨_,hh⟩ := g.product_exists re pr shift.1 shift.1
  obtain ⟨_,cube⟩ := g.product_exists re pr (product_axis hh) shift.1
  have a := volume_cross p hA hD xy hh diag
  have b := volume_cross p hB hC mn hh off
  have det := g.commute ho (g.left_dist re pr hb inside cube b a)
  constructor
  · intro sub
    exact ⟨_,(p.times_iff _ _ _).mpr hh,(p.times_iff _ _ _).mpr (g.cancel ho det sub ▸ cube)⟩
  · rintro ⟨_,sq,out⟩
    have rays := g.full_rays re pr
    obtain rfl := rays.single ((p.times_iff _ _ _).mp sq) hh
    exact rays.single cube ((p.times_iff _ _ _).mp out) ▸ det

theorem volume_shift_single (a : NativeIncidenceDiagram.Shift Q e f x y h)
    (b : NativeIncidenceDiagram.Shift Q e f x y n) : h=n := by
  obtain ⟨_,g,r,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,pa,sa⟩ := a
  obtain ⟨_,pb,sb⟩ := b
  obtain rfl := g.pairing_unique r pr pa pb
  exact g.single ho sa sb

theorem volume_stretch (shift : NativeIncidenceDiagram.Shift Q e f x y h)
    (w : X) : ∃ z, Stretch Q e f x y w z := by
  obtain ⟨_,g,r,pr⟩ := p.toPanel
  obtain ⟨_,atw⟩ := g.pairing_exists r pr w y
  obtain ⟨v,scale⟩ := g.gram_multiple r pr (gram_axis atw) x
  obtain ⟨a,add⟩ := g.point_add r w v
  have rh : Radial Q e h := by obtain ⟨_,_,s⟩ := shift; exact s.1
  obtain ⟨_,out⟩ := g.gram_multiple r pr rh a
  exact ⟨_,_,atw,_,scale,_,add,h,shift,out⟩

theorem volume_entry (shift : NativeIncidenceDiagram.Shift Q e f x y h)
    (stretch : Stretch Q e f x y w z) (wy : Pairing Q e f w y u)
    (wx : Pairing Q e f w q a) (xx : Pairing Q e f x q b)
    (zx : Pairing Q e f z q c) :
    ∃ v t, Times Q e f b u v ∧ Plus Q e f a v t ∧ Times Q e f h t c := by
  obtain ⟨hb,g,r,pr⟩ := p.toPanel
  obtain ⟨_,atw,v,sc,t,add,_,sh,out⟩ := stretch
  obtain rfl := g.pairing_unique r pr atw wy
  obtain rfl := volume_shift_single p sh shift
  obtain ⟨_,vq⟩ := g.pairing_exists r pr v q
  obtain ⟨_,tq⟩ := g.pairing_exists r pr t q
  exact ⟨_,_,p.drawing_comm (g.gram_scale r pr hb sc xx vq),
    g.gram_add r pr hb add wx vq tq,g.gram_scale r pr hb out tq zx⟩
theorem volume_det {A B C D : X} (shift : NativeIncidenceDiagram.Shift Q e f x y h)
    (se : Stretch Q e f x y e w) (sf : Stretch Q e f x y f q)
    (ge : Grid Q e f A B w) (gf : Grid Q e f C D q)
    (diag : Times Q e f A D l) (off : Times Q e f B C k) :
    Difference Q e f l k z ↔ Cube Q e h z := by
  obtain ⟨_,g,r,pr⟩ := p.toPanel
  obtain ⟨o,ho⟩ := r.origin
  have unit := g.on_axis (a:=e) (.inl rfl) ho
  have other := g.mark_from_projection pr p.incidence.unit ho
  obtain ⟨_,⟨_,_,_,_,_,_,_,_,gx,gy,cu,cv,au,bv,sum⟩,plus⟩ := id shift
  have ey := p.hermitian (Direction.pair_first p gy) cu
  have fy := p.hermitian (Direction.pair_second p gy) cv
  have xe := Direction.pair_first p gx
  have xf := Direction.pair_second p gx
  obtain ⟨_,_,u,er,hA⟩ := volume_entry p shift se ey (Direction.pair_first p unit) xe
    (Direction.pair_first p ge)
  obtain ⟨_,_,bu,omb,hB⟩ := volume_entry p shift se ey (Direction.pair_second p unit) xf
    (Direction.pair_second p ge)
  obtain ⟨_,_,av,onc,hC⟩ := volume_entry p shift sf fy (Direction.pair_first p other) xe
    (Direction.pair_first p gf)
  obtain ⟨_,_,v,et,hD⟩ := volume_entry p shift sf fy (Direction.pair_second p other) xf
    (Direction.pair_second p gf)
  obtain rfl := (g.full_rays r pr).single u au
  obtain rfl := (g.full_rays r pr).single v bv
  obtain rfl := g.single ho omb (g.commute ho (g.plus_zero (product_axis bu) ho))
  obtain rfl := g.single ho onc (g.commute ho (g.plus_zero (product_axis av) ho))
  exact volume_factor p au bv bu av sum plus er et hA hB hC hD diag off

theorem volume_area (shift : NativeIncidenceDiagram.Shift Q e f x y h)
    (se : Stretch Q e f x y e w) (sf : Stretch Q e f x y f q) (z : X) :
    Area Q e f w q z ↔ Cube Q e h z := by
  constructor
  · rintro ⟨_,_,_,_,_,_,ge,gf,diag,off,sub⟩
    exact (volume_det p shift se sf ge gf diag off).mp sub
  · intro cube
    obtain ⟨_,g,r,pr⟩ := p.toPanel
    obtain ⟨_,_,ge⟩ := g.grid.cover w
    obtain ⟨_,_,gf⟩ := g.grid.cover q
    obtain ⟨_,diag⟩ := g.product_exists r pr ge.1 gf.2.1
    obtain ⟨_,off⟩ := g.product_exists r pr ge.2.1 gf.1
    exact ⟨_,_,_,_,_,_,ge,gf,diag,off,(volume_det p shift se sf ge gf diag off).mpr cube⟩

theorem volume_iff (x y z : X) : Volume Q e f x y z ↔
    ∃ h, NativeIncidenceDiagram.Shift Q e f x y h ∧ Cube Q e h z := by
  constructor
  · rintro ⟨_,se,_,sf,area⟩
    obtain ⟨_,_,_,_,_,_,h,shift,_⟩ := id se
    exact ⟨h,shift,(volume_area p shift se sf z).mp area⟩
  · rintro ⟨_,shift,cube⟩
    obtain ⟨_,se⟩ := volume_stretch p shift e
    obtain ⟨_,sf⟩ := volume_stretch p shift f
    exact ⟨_,se,_,sf,(volume_area p shift se sf z).mpr cube⟩

#print axioms volume_cross
#print axioms volume_factor
#print axioms volume_shift_single
#print axioms volume_stretch
#print axioms volume_entry
#print axioms volume_det
#print axioms volume_area
#print axioms volume_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
