import NativeAreaWedgeLinear

/-! Stretch preserves every combination of two input vectors, including when its shift vanishes. -/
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

def wedge_vec (Q : X → X → Prop) (e f a b x y z : X) :=
  ∀ {u v r s t w}, Grid Q e f u v x → Grid Q e f r s y → Grid Q e f t w z →
    wedge_mix Q e f a b u r t ∧ wedge_mix Q e f a b v s w

theorem wedge_vec_intro (gx : Grid Q e f u v x) (gy : Grid Q e f r s y) (gz : Grid Q e f t w z)
    (m : wedge_mix Q e f a b u r t) (n : wedge_mix Q e f a b v s w) :
    wedge_vec Q e f a b x y z := by
  intro _ _ _ _ _ _ hx hy hz
  obtain ⟨rfl,rfl⟩ := p.moves.point_labels p.reflection gx hx
  obtain ⟨rfl,rfl⟩ := p.moves.point_labels p.reflection gy hy
  obtain ⟨rfl,rfl⟩ := p.moves.point_labels p.reflection gz hz
  exact ⟨m,n⟩

theorem wedge_vec_frame (gz : Grid Q e f a b z) : wedge_vec Q e f a b e f z := by
  obtain ⟨_,m,g,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := g.origin
  exact wedge_vec_intro p (m.on_axis (.inl rfl) ho)
    (m.mark_from_projection pr (m.unit_from_reflection g) ho) gz
    ⟨_,_,m.times_one g gz.1,p.mul_zero gz.2.1 ho,m.plus_zero gz.1 ho⟩
    ⟨_,_,p.mul_zero gz.1 ho,m.times_one g gz.2.1,m.commute ho (m.plus_zero gz.2.1 ho)⟩

theorem wedge_vec_pair (sub : wedge_vec Q e f a b x y z)
    (tx : Pairing Q e f x k u) (ty : Pairing Q e f y k v) (tz : Pairing Q e f z k t) :
    wedge_mix Q e f a b u v t := by
  obtain ⟨_,m,g,_⟩ := p.toPanel
  obtain ⟨_,_,_,_,_,_,_,_,gx,hx,px,qx,rx,sx,ax⟩ := tx
  obtain ⟨_,_,_,_,_,_,_,_,gy,hy,py,qy,ry,sy,ay⟩ := ty
  obtain ⟨_,_,_,_,_,_,_,_,gz,hz,pz,qz,rz,sz,az⟩ := tz
  obtain ⟨rfl,rfl⟩ := m.point_labels g hx hy
  obtain ⟨rfl,rfl⟩ := m.point_labels g hx hz
  obtain rfl := g.functional m.grid g.origin m.make px py
  obtain rfl := g.functional m.grid g.origin m.make px pz
  obtain rfl := g.functional m.grid g.origin m.make qx qy
  obtain rfl := g.functional m.grid g.origin m.make qx qz
  obtain ⟨c,d⟩ := sub gx gy gz
  exact wedge_mix_add p (wedge_mix_mul p c rx ry rz) (wedge_mix_mul p d sx sy sz) ax ay az

theorem wedge_vec_fixed (sub : wedge_mix Q e f a b x y z)
    (tx : Scale Q e f x k u) (ty : Scale Q e f y k v) (tz : Scale Q e f z k t) :
    wedge_vec Q e f a b u v t := by
  obtain ⟨_,_,_,_,_,gx,px,qx,hx⟩ := tx
  obtain ⟨_,_,_,_,_,gy,py,qy,hy⟩ := ty
  obtain ⟨_,_,_,_,_,gz,pz,qz,hz⟩ := tz
  obtain ⟨rfl,rfl⟩ := p.moves.point_labels p.reflection gx gy
  obtain ⟨rfl,rfl⟩ := p.moves.point_labels p.reflection gx gz
  exact wedge_vec_intro p hx hy hz (wedge_mix_mul p sub px py pz) (wedge_mix_mul p sub qx qy qz)

theorem wedge_vec_add (sub : wedge_vec Q e f a b x y z) (add : wedge_vec Q e f a b r s w)
    (tx : AddPoint Q e f x r u) (ty : AddPoint Q e f y s v) (tz : AddPoint Q e f z w t) :
    wedge_vec Q e f a b u v t := by
  obtain ⟨_,_,_,_,_,_,gx,hx,px,qx,jx⟩ := tx
  obtain ⟨_,_,_,_,_,_,gy,hy,py,qy,jy⟩ := ty
  obtain ⟨_,_,_,_,_,_,gz,hz,pz,qz,jz⟩ := tz
  obtain ⟨c,d⟩ := sub gx gy gz
  obtain ⟨l,n⟩ := add hx hy hz
  exact wedge_vec_intro p jx jy jz (wedge_mix_add p c l px py pz) (wedge_mix_add p d n qx qy qz)

theorem wedge_vec_scale (sub : wedge_vec Q e f a b x y z)
    (tx : Scale Q e f k x u) (ty : Scale Q e f k y v) (tz : Scale Q e f k z t) :
    wedge_vec Q e f a b u v t := by
  obtain ⟨_,_,_,_,_,gx,px,qx,hx⟩ := tx
  obtain ⟨_,_,_,_,_,gy,py,qy,hy⟩ := ty
  obtain ⟨_,_,_,_,_,gz,pz,qz,hz⟩ := tz
  obtain ⟨c,d⟩ := sub gx gy gz
  exact wedge_vec_intro p hx hy hz
    (wedge_mix_mul p c (p.drawing_comm px) (p.drawing_comm py) (p.drawing_comm pz))
    (wedge_mix_mul p d (p.drawing_comm qx) (p.drawing_comm qy) (p.drawing_comm qz))

theorem wedge_shift_single (a1 : NativeIncidenceDiagram.Shift Q e f x y r)
    (a2 : NativeIncidenceDiagram.Shift Q e f x y s) : r=s := by
  obtain ⟨_,ho⟩ := p.reflection.origin
  obtain ⟨_,a1,s1⟩ := a1
  obtain ⟨_,a2,s2⟩ := a2
  obtain rfl := p.moves.pairing_unique p.reflection p.projection a1 a2
  exact p.moves.single ho s1 s2

theorem wedge_stretch (sub : wedge_vec Q e f a b x y z)
    (tx : Stretch Q e f j k x u) (ty : Stretch Q e f j k y v) (tz : Stretch Q e f j k z t) :
    wedge_vec Q e f a b u v t := by
  obtain ⟨_,px,_,qx,_,ax,_,hx,sx⟩ := tx
  obtain ⟨_,py,_,qy,_,ay,_,hy,sy⟩ := ty
  obtain ⟨_,pz,_,qz,_,az,_,hz,sz⟩ := tz
  obtain rfl := wedge_shift_single p hx hy
  obtain rfl := wedge_shift_single p hx hz
  have mid := wedge_vec_fixed p (wedge_vec_pair p sub px py pz) qx qy qz
  exact wedge_vec_scale p (wedge_vec_add p sub mid ax ay az) sx sy sz

#print axioms wedge_vec
#print axioms wedge_vec_intro
#print axioms wedge_vec_frame
#print axioms wedge_vec_pair
#print axioms wedge_vec_fixed
#print axioms wedge_vec_add
#print axioms wedge_vec_scale
#print axioms wedge_shift_single
#print axioms wedge_stretch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
