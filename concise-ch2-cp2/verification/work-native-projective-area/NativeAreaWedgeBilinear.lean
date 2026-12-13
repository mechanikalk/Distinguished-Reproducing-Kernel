import NativeAreaWedgeVector

/-! The oriented area is alternating and linear in each input. Coordinate labels are unique even when point representatives need not be. -/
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

theorem wedge_total (x y : X) : ∃ z, Area Q e f x y z := by
  obtain ⟨_,m,g,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := g.origin
  obtain ⟨_,_,gx⟩ := m.grid.cover x
  obtain ⟨_,_,gy⟩ := m.grid.cover y
  obtain ⟨_,ad⟩ := m.product_exists g pr gx.1 gy.2.1
  obtain ⟨_,bc⟩ := m.product_exists g pr gx.2.1 gy.1
  obtain ⟨_,sub⟩ := m.solve ho (product_axis bc) (product_axis ad)
  exact ⟨_,_,_,_,_,_,_,gx,gy,ad,bc,sub⟩

theorem wedge_single (a1 : Area Q e f x y u) (a2 : Area Q e f x y v) : u=v := by
  obtain ⟨_,m,g,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := g.origin
  obtain ⟨_,_,_,_,_,_,gx,gy,ax,bx,sx⟩ := a1
  obtain ⟨_,_,_,_,_,_,hx,hy,ay,by',sy⟩ := a2
  obtain ⟨rfl,rfl⟩ := m.point_labels g gx hx
  obtain ⟨rfl,rfl⟩ := m.point_labels g gy hy
  obtain rfl := (m.full_rays g pr).single ax ay
  obtain rfl := (m.full_rays g pr).single bx by'
  exact m.cancel ho sx sy

theorem wedge_axis (h : Area Q e f x y t) : Radial Q e t := by
  obtain ⟨_,ho⟩ := p.reflection.origin
  obtain ⟨_,_,_,_,_,_,_,_,_,_,sub⟩ := h
  exact ((p.moves.vertical ho).mpr sub).axes.2.1

theorem wedge_frame : Area Q e f e f e := by
  obtain ⟨_,m,g,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := g.origin
  exact ⟨_,_,_,_,_,_,m.on_axis (.inl rfl) ho,
    m.mark_from_projection pr (m.unit_from_reflection g) ho,
    m.one_times (.inl rfl),p.mul_zero (zero_axis ho) ho,m.commute ho (m.plus_zero (.inl rfl) ho)⟩

theorem wedge_self (x : X) (ho : Origin Q o) : Area Q e f x x o := by
  obtain ⟨_,m,g,pr⟩ := p.toPanel
  obtain ⟨_,_,gx⟩ := m.grid.cover x
  obtain ⟨_,ab⟩ := m.product_exists g pr gx.1 gx.2.1
  exact ⟨_,_,_,_,_,_,gx,gx,ab,p.drawing_comm ab,m.plus_zero (product_axis ab) ho⟩

theorem wedge_flip (a1 : Area Q e f x y u) (a2 : Area Q e f y x v) :
    Opposite Q e f u v := by
  obtain ⟨hb,m,g,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := g.origin
  obtain ⟨_,sum⟩ := m.sum_exists ho (wedge_axis p a1) (wedge_axis p a2)
  obtain ⟨_,_,_,_,_,_,gx,gy,ax,bx,sx⟩ := a1
  obtain ⟨_,_,_,_,_,_,hy,hx,ay,by',sy⟩ := a2
  obtain ⟨rfl,rfl⟩ := m.point_labels g gx hx
  obtain ⟨rfl,rfl⟩ := m.point_labels g gy hy
  obtain rfl := (m.full_rays g pr).single ax (p.drawing_comm by')
  obtain rfl := (m.full_rays g pr).single bx (p.drawing_comm ay)
  have eq := m.cancel ho (m.regroup g pr hb sx sum sy) (m.plus_zero (product_axis bx) ho)
  exact ⟨_,eq.symm ▸ ho,sum⟩

theorem wedge_left (sub : wedge_vec Q e f a b x y z)
    (tx : Area Q e f x k u) (ty : Area Q e f y k v) (tz : Area Q e f z k t) :
    wedge_mix Q e f a b u v t := by
  obtain ⟨_,_,_,_,_,_,gx,hx,rx,sx,ax⟩ := tx
  obtain ⟨_,_,_,_,_,_,gy,hy,ry,sy,ay⟩ := ty
  obtain ⟨_,_,_,_,_,_,gz,hz,rz,sz,az⟩ := tz
  obtain ⟨rfl,rfl⟩ := p.moves.point_labels p.reflection hx hy
  obtain ⟨rfl,rfl⟩ := p.moves.point_labels p.reflection hx hz
  obtain ⟨c,d⟩ := sub gx gy gz
  exact wedge_mix_diff p (wedge_mix_mul p c rx ry rz) (wedge_mix_mul p d sx sy sz) ax ay az

theorem wedge_right (sub : wedge_vec Q e f a b x y z)
    (tx : Area Q e f k x u) (ty : Area Q e f k y v) (tz : Area Q e f k z t) :
    wedge_mix Q e f a b u v t := by
  obtain ⟨_,_,_,_,_,_,hx,gx,rx,sx,ax⟩ := tx
  obtain ⟨_,_,_,_,_,_,hy,gy,ry,sy,ay⟩ := ty
  obtain ⟨_,_,_,_,_,_,hz,gz,rz,sz,az⟩ := tz
  obtain ⟨rfl,rfl⟩ := p.moves.point_labels p.reflection hx hy
  obtain ⟨rfl,rfl⟩ := p.moves.point_labels p.reflection hx hz
  obtain ⟨c,d⟩ := sub gx gy gz
  exact wedge_mix_diff p
    (wedge_mix_mul p d (p.drawing_comm rx) (p.drawing_comm ry) (p.drawing_comm rz))
    (wedge_mix_mul p c (p.drawing_comm sx) (p.drawing_comm sy) (p.drawing_comm sz)) ax ay az

#print axioms wedge_total
#print axioms wedge_single
#print axioms wedge_axis
#print axioms wedge_frame
#print axioms wedge_self
#print axioms wedge_flip
#print axioms wedge_left
#print axioms wedge_right
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
