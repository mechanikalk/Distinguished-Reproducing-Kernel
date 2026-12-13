import NativeSeedCube

/-! Extend equal-length pairs to global isometries of the entire
table of inner products. The isometry is presented on representatives,
with every point in every input and output row allowed. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open PencilMoves (gram_axis)

def Common (Q : X → X → Prop) (e f x y u v : X) :=
  ∃ k, Pairing Q e f x y k ∧ Pairing Q e f u v k

/-- Write the two arguments with the same coefficient and the same
remainder. The remainder is perpendicular to the difference. -/
def Align (Q : X → X → Prop) (e f x y z w : X) :=
  ∃ t a b d, Scale Q e f t x a ∧ Scale Q e f t y b ∧
    AddPoint Q e f a d z ∧ AddPoint Q e f b d w ∧ Common Q e f d x d y

theorem Align.flip (az : Align Q e f x y z w) : Align Q e f y x w z := by
  obtain ⟨t,a,b,d,g,j,m,n,k,l,r⟩ := az
  exact ⟨t,b,a,d,j,g,n,m,k,r,l⟩

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem reverse_common (c : Common Q e f x y u v) : Common Q e f y x v u := by
  obtain ⟨_,left,right⟩ := c
  obtain ⟨_,star⟩ := h.moves.conjugate_exists h.reflection (gram_axis left)
  exact ⟨_,h.hermitian left star,h.hermitian right star⟩

theorem common_add (m : Scale Q e f t x a) (n : Scale Q e f t y b)
    (g : AddPoint Q e f a d z) (j : AddPoint Q e f b d w)
    (l : Common Q e f x u y v) (k : Common Q e f d u d v) :
    Common Q e f z u w v := by
  obtain ⟨no,p,r,pr⟩ := h.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,lx,ly⟩ := l
  obtain ⟨_,ku,kv⟩ := k
  obtain ⟨_,ga⟩ := p.pairing_exists r pr a u
  obtain ⟨_,gb⟩ := p.pairing_exists r pr b v
  obtain rfl := (p.full_rays r pr).single (p.gram_scale r pr no m lx ga) (p.gram_scale r pr no n ly gb)
  obtain ⟨_,gz⟩ := p.pairing_exists r pr z u
  obtain ⟨_,gw⟩ := p.pairing_exists r pr w v
  have eq := p.single ho (p.gram_add r pr no g ga ku gz) (p.gram_add r pr no j gb kv gw)
  exact ⟨_,gz,eq.symm ▸ gw⟩

theorem aligns (xx : Pairing Q e f x x a) (yy : Pairing Q e f y y a)
    (zw : Align Q e f x y z w) (uv : Align Q e f x y u v) :
    Common Q e f z u w v := by
  obtain ⟨_,_,_,d,m,n,g,j,dd⟩ := zw
  obtain ⟨_,_,_,s,mm,nn,gg,jj,ss⟩ := uv
  obtain ⟨_,sd⟩ := h.moves.pairing_exists h.reflection h.projection s d
  exact h.common_add m n g j
    (h.reverse_common (h.common_add mm nn gg jj ⟨_,xx,yy⟩ ss))
    (h.reverse_common (h.common_add mm nn gg jj (h.reverse_common dd) ⟨_,sd,sd⟩))

theorem align_total (sub : AddPoint Q e f k v l) (xk : Pairing Q e f x v c)
    (nc : ¬ Origin Q c) (ends : (x=k ∧ y=l) ∨ (x=l ∧ y=k)) (z : X) :
    ∃ w, Align Q e f x y z w := by
  obtain ⟨no,p,r,pr⟩ := h.toPanel
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨_,zv⟩ := p.pairing_exists r pr z v
  obtain ⟨t,rt,prod,_⟩ := p.divide pr (gram_axis xk) nc (gram_axis zv)
  obtain ⟨a,m⟩ := p.gram_multiple r pr rt x
  obtain ⟨b,n⟩ := p.gram_multiple r pr rt y
  obtain ⟨d,g⟩ := p.point_solve r a z
  obtain ⟨w,j⟩ := p.point_add r b d
  refine ⟨w,t,a,b,d,m,n,g,j,?_⟩
  obtain ⟨_,av⟩ := p.pairing_exists r pr a v
  obtain ⟨_,dv⟩ := p.pairing_exists r pr d v
  obtain rfl := (p.full_rays r pr).single (p.gram_scale r pr no m xk av) (h.drawing_comm prod)
  have eq0 := p.cancel ho (p.gram_add r pr no g av dv zv)
    (p.plus_zero (gram_axis av) ho)
  obtain ⟨ch,_,_,conj⟩ := p.conj_map r
  obtain ⟨_,co⟩ := p.conjugate_exists r (zero_axis ho)
  obtain rfl := p.zero_unique (conj co ▸ (ch.origin o).mp ho) ho
  have vd := h.hermitian (eq0 ▸ dv : Pairing Q e f d v o) co
  obtain ⟨_,kd⟩ := p.pairing_exists r pr k d
  obtain ⟨_,ld⟩ := p.pairing_exists r pr l d
  obtain rfl := p.single ho (p.gram_add r pr no sub kd vd ld) (p.plus_zero (gram_axis kd) ho)
  apply h.reverse_common
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,kd,ld⟩
  · exact ⟨_,ld,kd⟩

theorem align_base (x y : X) : Align Q e f x y x y := by
  obtain ⟨_,p,r,_⟩ := h.toPanel
  obtain ⟨o,ho⟩ := r.origin
  have fixed (u : X) : Scale Q e f e u u := by
    obtain ⟨_,_,gu⟩ := p.grid.cover u
    exact ⟨.inl rfl,_,_,_,_,gu,p.one_times gu.1,p.one_times gu.2.1,gu⟩
  exact ⟨e,x,y,o,fixed x,fixed y,p.point_comm r (p.point_zero ho x),
    p.point_comm r (p.point_zero ho y),o,h.zero_pair ho x,h.zero_pair ho y⟩

theorem change_sum (g : AddPoint Q e f x y z) (same : SameRow Q z w) : AddPoint Q e f x y w := by
  obtain ⟨_,_,_,_,_,_,gx,gy,add,more,gz⟩ := g
  obtain ⟨_,_,gw⟩ := h.moves.grid.cover w
  obtain ⟨rfl,rfl⟩ := h.incidence.coords h.movements gz gw same
  exact ⟨_,_,_,_,_,_,gx,gy,add,more,gw⟩

theorem alignment (xx : Pairing Q e f x x a) (yy : Pairing Q e f y y a)
    (sub : AddPoint Q e f y v x) (xv : Pairing Q e f x v b) (yv : Pairing Q e f y v c)
    (nb : ¬ Origin Q b) (nc : ¬ Origin Q c) : PairAction Q e f (Align Q e f x y) := by
  refine ⟨h.align_total sub xv nb (.inr ⟨rfl,rfl⟩),?_,?_,?_⟩
  · intro z
    obtain ⟨_,g⟩ := h.align_total sub yv nc (.inl ⟨rfl,rfl⟩) z
    exact ⟨_,g.flip⟩
  · rintro _ _ _ _ s t ⟨_,_,_,_,m,n,g,j,k⟩
    exact ⟨_,_,_,_,m,n,h.change_sum g s,h.change_sum j t,k⟩
  · intro _ _ _ _ g j k
    obtain ⟨_,l,r⟩ := h.aligns xx yy g j
    exact ⟨fun a => h.moves.pairing_unique h.reflection h.projection l a ▸ r,
      fun b => h.moves.pairing_unique h.reflection h.projection r b ▸ l⟩

#print axioms alignment
#print axioms align_base
end ReciprocalPanel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
