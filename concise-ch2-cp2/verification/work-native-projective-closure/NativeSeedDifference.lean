import NativeSeedPositiveRoot

/-! Equal-length vectors in different incidence rows have nonzero inner
products with their difference. Only scalar-line definiteness is used. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Conjugate Pairing Numeral)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c o u v : X}

open NativeIncidencePlane (AddPoint)

theorem row_cases (h : Three Q e f i) (x y : X) : SameRow Q x y ∨ ¬ SameRow Q x y := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,_,gx⟩ := p.grid.cover x
  obtain ⟨_,_,gy⟩ := p.grid.cover y
  have rows := p.row_labels r pr h.no_box gx gy
  rcases p.axis_split r gx.1 gy.1 with a|a
  · rcases p.axis_split r gx.2.1 gy.2.1 with b|b
    · exact .inl (rows.mpr ⟨a,b⟩)
    · exact .inr (fun g => b (rows.mp g).2)
  · exact .inr (fun g => a (rows.mp g).1)

private theorem axis_of_pair (g : Pairing Q e f x y a) : Radial Q e a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,sum⟩ := g
  exact sum.1

private theorem difference_nonzero (h : Three Q e f i) (neq : ¬ SameRow Q x y)
    (sub : AddPoint Q e f y v x) : ¬ Origin Q v := by
  intro ov
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,_,_,_,_,_,gy,gv,s,t,gx⟩ := sub
  obtain ⟨rfl,rfl⟩ := p.point_labels r gv (p.on_axis (zero_axis ov) ov)
  exact neq ((p.row_labels r pr h.no_box gx gy).mpr
    ⟨p.single ov s (p.plus_zero gy.1 ov),p.single ov t (p.plus_zero gy.2.1 ov)⟩)

theorem slopes (h : Three Q e f i) (marks : MarkNorms Q e f) (nx : Pairing Q e f x x a)
    (ny : Pairing Q e f y y a) (neq : ¬ SameRow Q x y) (sub : AddPoint Q e f y v x)
    (b0 : Pairing Q e f x v b) (c0 : Pairing Q e f y v c) : ¬ Origin Q b ∧ ¬ Origin Q c := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨_,ca⟩ := p.conjugate_exists r (axis_of_pair nx)
  have fixed : Conjugate Q e f a a := p.pairing_unique r pr (h.hermitian nx ca) nx ▸ ca
  obtain ⟨_,yx⟩ := p.pairing_exists r pr y x
  obtain ⟨_,xy⟩ := p.pairing_exists r pr x y
  obtain ⟨_,vv⟩ := p.pairing_exists r pr v v
  have unequal : ¬ Pairing Q e f y x a := by
    intro hit
    have back := h.hermitian hit fixed
    obtain ⟨_,vx⟩ := p.pairing_exists r pr v x
    obtain ⟨_,vy⟩ := p.pairing_exists r pr v y
    have za := p.plus_zero (axis_of_pair nx) ho
    have z1 := p.cancel ho (p.gram_add r pr h.no_box sub hit vx nx) za
    have z2 := p.cancel ho (p.gram_add r pr h.no_box sub ny vy back) za
    have vxo : Pairing Q e f v x o := z1 ▸ vx
    have vyo : Pairing Q e f v y o := z2 ▸ vy
    have star := h.real_conj (h.real_zero ho)
    have add := p.gram_add r pr h.no_box sub (h.hermitian vyo star) vv (h.hermitian vxo star)
    have z := p.cancel ho add (p.plus_zero (zero_axis ho) ho)
    exact difference_nonzero h neq sub ((scalar_definite h marks vv).mp (z.symm ▸ ho))
  constructor
  · intro ob
    have vx := h.hermitian b0 (h.real_conj (h.real_zero ob))
    have sum := p.gram_add r pr h.no_box sub yx vx nx
    exact unequal (p.single ho (p.plus_zero (axis_of_pair yx) ob) sum ▸ yx)
  · intro oc
    have vy := h.hermitian c0 (h.real_conj (h.real_zero oc))
    have sum := p.gram_add r pr h.no_box sub ny vy xy
    exact unequal (h.hermitian (p.single ho sum (p.plus_zero (axis_of_pair nx) oc) ▸ xy) fixed)

#print axioms row_cases
#print axioms slopes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
