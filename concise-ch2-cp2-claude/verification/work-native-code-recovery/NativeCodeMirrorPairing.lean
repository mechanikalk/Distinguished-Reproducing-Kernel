import NativeProfileSolution

/-! Negating both inputs of one Hermitian coordinate leaves its
product unchanged. A simultaneous quarter turn exchanges the two
summands. A simultaneous mirror preserves them in their original
order. In either case the scalar output is literally the same point. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Conjugate Pairing AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w u v a b c d o : X}

variable (h : Three Q e f i)
include h

theorem opposite_product (ox : Opposite Q e f x u) (oy : Opposite Q e f y v)
    (prod : Times Q e f x y z) : Times Q e f u v z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨o,ho,add⟩ := ox
  obtain ⟨_,hj,other⟩ := oy
  have ax := ((p.vertical ho).mpr add).axes
  have ay := ((p.vertical hj).mpr other).axes
  have zero {a : X} (ha : Radial Q e a) : Times Q e f a o o :=
    ⟨a,e,p.on_axis ha ho,p.on_axis (.inl rfl) ho,ha⟩
  obtain ⟨_,xv⟩ := p.product_exists r t ax.1 ay.2.1
  obtain ⟨_,uv⟩ := p.product_exists r t ax.2.1 ay.2.1
  have left := p.left_dist r t h.no_box ((p.zero_unique hj ho) ▸ other) prod xv (zero ax.1)
  have right := p.left_dist r t h.no_box add (h.drawing_comm xv)
    (h.drawing_comm uv) (zero ay.2.1)
  exact p.cancel ho right (p.commute ho left) ▸ uv

theorem opposite_coordinate (ox : Opposite Q e f x u) (oy : Opposite Q e f y v)
    (star : Conjugate Q e f y w) (prod : Times Q e f x w z) :
    ∃ b, Conjugate Q e f v b ∧ Times Q e f u b z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho,add⟩ := id oy
  obtain ⟨_,cv⟩ := p.conjugate_exists r ((p.vertical ho).mpr add).axes.2.1
  exact ⟨_,cv,opposite_product h ox ((p.conj_opposite r star cv).mp oy) prod⟩

theorem pairing_transport (forward : ∀ {z}, Pairing Q e f x y z → Pairing Q e f u v z)
    (z : X) : Pairing Q e f x y z ↔ Pairing Q e f u v z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,left⟩ := p.pairing_exists r t x y
  exact ⟨forward,fun right => p.pairing_unique r t (forward left) right ▸ left⟩

theorem turn_pairing (tx : Turn Q e f x u) (ty : Turn Q e f y v) (z : X) :
    Pairing Q e f x y z ↔ Pairing Q e f u v z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  refine pairing_transport h (fun pair => ?_) z
  obtain ⟨_,_,_,_,_,_,_,_,gx,gy,ca,cb,ma,mb,sum⟩ := pair
  obtain ⟨_,ox,gu⟩ := p.turn_grid r gx tx
  obtain ⟨_,oy,gv⟩ := p.turn_grid r gy ty
  obtain ⟨_,cc,mc⟩ := opposite_coordinate h ox oy ca ma
  exact ⟨_,_,_,_,_,_,_,_,gu,gv,cb,cc,mb,mc,p.commute ho sum⟩

theorem mirror_pairing (mx : Mirror Q e f x u) (my : Mirror Q e f y v) (z : X) :
    Pairing Q e f x y z ↔ Pairing Q e f u v z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  refine pairing_transport h (fun pair => ?_) z
  obtain ⟨_,_,_,_,_,_,_,_,gx,gy,ca,cb,ma,mb,sum⟩ := pair
  obtain ⟨_,ox,gu⟩ := p.mirror_grid r gx mx
  obtain ⟨_,oy,gv⟩ := p.mirror_grid r gy my
  obtain ⟨_,cc,mc⟩ := opposite_coordinate h ox oy cb mb
  exact ⟨_,_,_,_,_,_,_,_,gu,gv,ca,cc,ma,mc,sum⟩

#print axioms opposite_product
#print axioms opposite_coordinate
#print axioms pairing_transport
#print axioms turn_pairing
#print axioms mirror_pairing
end Concise.NativeIncidenceDiagram.LocalBook.Profile
