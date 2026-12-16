import NativeAreaSlope

/-! Compute the pairing of the output and verify the implicit equation in every column. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (p : ReciprocalPanel Q e f i)
include p

theorem stretch_exists (x y w : X) : ∃ v, Stretch Q e f x y w v := by
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨_,k⟩ := m.pairing_exists r s w y
  obtain ⟨a,a1⟩ := m.gram_multiple r s (gram_axis k) x
  obtain ⟨b,b1⟩ := m.point_add r w a
  obtain ⟨_,hh⟩ := m.signed_exists r s true x y
  obtain ⟨_,c⟩ := m.gram_multiple r s (PencilMoves.signed_axis hh) b
  exact ⟨_,_,k,_,a1,b,b1,_,hh,c⟩

theorem stretch_pair (base : NativeIncidenceDiagram.Shift Q e f x y h)
    (st : Stretch Q e f x y w v) (kv : Pairing Q e f v y l) (kw : Pairing Q e f w y k)
    (hk : Times Q e f h k g) : Times Q e f h g l := by
  obtain ⟨hb,m,r,s⟩ := p.toPanel
  obtain ⟨_,kw',u,scale,d,add,_,base',endp⟩ := st
  obtain rfl := shift_eq p base base'
  obtain rfl := m.pairing_unique r s kw kw'
  obtain ⟨_,ky,plus⟩ := base
  obtain ⟨_,uy⟩ := m.pairing_exists r s u y
  obtain ⟨_,dy⟩ := m.pairing_exists r s d y
  have inc := m.gram_scale r s hb scale ky uy
  have step := m.right_dist r s hb plus (m.one_times (gram_axis kw)) (p.drawing_comm inc) hk
  obtain ⟨_,ho⟩ := r.origin
  obtain rfl := m.single ho step (m.gram_add r s hb add kw uy dy)
  exact m.gram_scale r s hb endp dy kv

theorem stretch_slope (base : NativeIncidenceDiagram.Shift Q e f x y h)
    (ax : Scale Q e f h a x) (st : Stretch Q e f x y w v) : Slope Q e f y h a w v := by
  intro j l b c d u z vy aj wj vj lb hc
  obtain ⟨hb,m,r,s⟩ := p.toPanel
  obtain ⟨_,wy⟩ := m.pairing_exists r s w y
  obtain ⟨_,hk⟩ := m.product_exists r s ax.1 (gram_axis wy)
  have hg := stretch_pair p base st vy wy hk
  obtain ⟨_,wy',t,scale,n,add,_,base',endp⟩ := st
  obtain rfl := shift_eq p base base'
  obtain rfl := m.pairing_unique r s wy wy'
  obtain ⟨_,xj⟩ := m.pairing_exists r s x j
  obtain ⟨_,tj⟩ := m.pairing_exists r s t j
  obtain ⟨_,nj⟩ := m.pairing_exists r s n j
  obtain ⟨_,gx⟩ := m.product_exists r s (product_axis hk) (gram_axis xj)
  obtain ⟨_,ht⟩ := m.product_exists r s ax.1 (gram_axis tj)
  obtain rfl := shuffle p hg (m.gram_scale r s hb ax aj xj) lb gx
  obtain rfl := m.mul_assoc r s hb hk (m.gram_scale r s hb scale xj tj) gx ht
  exact m.left_dist r s hb (m.gram_add r s hb (m.point_comm r add) tj wj nj) ht hc
    (m.gram_scale r s hb endp nj vj)

#print axioms stretch_exists
#print axioms stretch_pair
#print axioms stretch_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
