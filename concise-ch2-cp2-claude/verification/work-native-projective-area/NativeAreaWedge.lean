import NativeAreaWedgeBilinear

/-! Determinant covariance for any two marked column images. In particular a stretch multiplies the area of every ordered pair by its value on the frame. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate Pairing AddPoint)
open PencilMoves (zero_axis product_axis gram_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l h q n : X}
variable (p : ReciprocalPanel Q e f i)
include p

theorem wedge_expand (ax : Times Q e f a x u) (xt : Times Q e f x t v)
    (av : Times Q e f a v w) : Times Q e f u t w := by
  obtain ⟨hb,m,g,pr⟩ := p.toPanel
  obtain ⟨_,ut⟩ := m.product_exists g pr (product_axis ax) (wedge_axes xt).2
  exact m.mul_assoc g pr hb ax xt ut av ▸ ut

theorem wedge_columns (basis : Area Q e f x y d)
    (col : wedge_vec Q e f a b x y z)
    (xz : Area Q e f x z u) (yz : Area Q e f y z v)
    (yx : Area Q e f y x k) : Times Q e f b d u ∧ Times Q e f a k v := by
  obtain ⟨_,m,g,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := g.origin
  obtain ⟨_,_,aa,bd,first⟩ := wedge_right p col (wedge_self p x ho) basis xz
  obtain ⟨_,_,ak,bb,last⟩ := wedge_right p col yx (wedge_self p y ho) yz
  have za := (m.full_rays g pr).single aa (p.mul_zero (wedge_axes aa).1 ho)
  have zb := (m.full_rays g pr).single bb (p.mul_zero (wedge_axes bb).1 ho)
  exact ⟨m.single ho (m.plus_zero (product_axis bd) (za.symm ▸ ho)) (m.commute ho first) ▸ bd,
    m.single ho (m.plus_zero (product_axis ak) (zb.symm ▸ ho)) last ▸ ak⟩

theorem wedge_change {a' b' : X} (basis : Area Q e f x y d)
    (gr : Grid Q e f a b u) (gs : Grid Q e f a' b' w)
    (vr : wedge_vec Q e f a b x y r) (vs : wedge_vec Q e f a' b' x y s)
    (pre : Area Q e f u w l) (post : Area Q e f r s c) :
    Times Q e f d l c := by
  obtain ⟨hb,m,g,pr⟩ := p.toPanel
  obtain ⟨_,sx⟩ := wedge_total p x s
  obtain ⟨_,sy⟩ := wedge_total p y s
  obtain ⟨_,yx⟩ := wedge_total p y x
  obtain ⟨o,ho,opp⟩ := wedge_flip p basis yx
  obtain ⟨b'd,a'k⟩ := wedge_columns p basis vs sx sy yx
  obtain ⟨_,_,ax,by',sum⟩ := wedge_left p vr sx sy post
  obtain ⟨_,out⟩ := m.product_exists g pr (wedge_axis p pre) (wedge_axis p basis)
  obtain ⟨_,_,_,_,_,_,gu,gw,ab',ba',sub⟩ := pre
  obtain ⟨rfl,rfl⟩ := m.point_labels g gr gu
  obtain ⟨rfl,rfl⟩ := m.point_labels g gs gw
  have left := wedge_expand p ab' b'd ax
  have right := wedge_expand p ba' a'k by'
  obtain ⟨_,mid⟩ := m.product_exists g pr (product_axis ba') (wedge_axis p basis)
  have diff := m.right_dist g pr hb sub mid out left
  have zero := m.left_dist g pr hb opp mid right (p.mul_zero (product_axis ba') ho)
  have last := m.regroup g pr hb (m.commute ho diff) zero sum
  exact m.single ho (m.plus_zero (product_axis out) ho) last ▸ p.drawing_comm out

theorem wedge_image (v : Volume Q e f x y d)
    (su : Stretch Q e f x y u r) (sw : Stretch Q e f x y w s)
    (a : Area Q e f u w b) (a' : Area Q e f r s c) :
    Times Q e f d b c := by
  obtain ⟨_,se,_,sf,basis⟩ := v
  obtain ⟨_,_,gu⟩ := p.moves.grid.cover u
  obtain ⟨_,_,gw⟩ := p.moves.grid.cover w
  exact wedge_change p basis gu gw (wedge_stretch p (wedge_vec_frame p gu) se sf su)
    (wedge_stretch p (wedge_vec_frame p gw) se sf sw) a a'

#print axioms wedge_expand
#print axioms wedge_columns
#print axioms wedge_change
#print axioms wedge_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
