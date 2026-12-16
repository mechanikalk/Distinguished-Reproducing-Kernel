import NativeFrameRays
import NativeFrameUnit

/-! A compatible radial relation induces multiplication on a marked
line. Only incidence and its radial tests occur in the definition.
The proof uses two comparison directions to read the multiplier. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Same Times Pairing Conjugate)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q T : X → X → Prop} {e f i x y z k t d o : X}

structure Dilation (Q T : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, T x y
  ray : ∀ {x y}, T x y → Radial Q x y
  compatible : ∀ {k x y u v}, ¬ Origin Q k → Same Q k x y → T x u → T y v → Same Q k u v

def ProjectiveTimes (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧
  ∃ T, Dilation Q T ∧ T e x ∧ T y z

variable (h : Three Q e f i)
include h

theorem scale_dilation (rx : Radial Q e x) :
    Dilation Q (fun y z => Scale Q e f x y z ∧ Radial Q y z) := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  refine ⟨fun y => probe_multiple h y rx,fun m => m.2,?_⟩
  intro k a b u v nk same ma mb
  obtain ⟨_,ha⟩ := p.pairing_exists r pr a k
  obtain ⟨_,hb⟩ := p.pairing_exists r pr b k
  obtain ⟨_,hu⟩ := p.pairing_exists r pr u k
  obtain ⟨_,hv⟩ := p.pairing_exists r pr v k
  obtain rfl := probe_rows_equal h same ha hb
  exact (probe_rows_iff h nk hu hv).mpr ((p.full_rays r pr).single
    (p.gram_scale r pr h.no_box ma.1 ha hu) (p.gram_scale r pr h.no_box mb.1 hb hv))

private theorem axis_ray (ry : Radial Q e y) (rz : Radial Q e z) : Radial Q y z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  rcases p.axis_split r ry rz with eq|ne
  · exact .inl eq
  right
  rintro ⟨w,yw,zw⟩
  obtain ⟨_,_,gw⟩ := p.grid.cover w
  exact ne (p.radial_neighbor r (p.full_rays r pr) gw.1 ry rz
    ((gw.2.2.1 y ry).mpr ((h.symmetric y w).mp yw))
    ((gw.2.2.1 z rz).mpr ((h.symmetric z w).mp zw)))

private theorem unit_column (gk : Grid Q e f e t k) : ¬ Origin Q k := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,rv,hit⟩ := p.radial_hit r pr (.inl rfl) (p.unit_from_reflection r)
  exact fun zero => zero _ ((gk.2.2.1 _ rv).mp hit)

theorem vertical_cross_value {a s : X} (ho : Origin Q o) (gd : Grid Q e f o a d)
    (gk : Grid Q e f e t k) (ct : Conjugate Q e f t s) (m : Times Q e f a s z) :
    Pairing Q e f d k z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  exact ⟨_,_,_,_,_,_,_,_,gd,gk,p.conj_unit r,ct,p.times_one r (zero_axis ho),m,
    p.commute ho (p.plus_zero (product_axis m) ho)⟩

theorem Dilation.second (m : Dilation Q T) (ho : Origin Q o)
    (tx : T e x) (td : T f d) : Grid Q e f o x d := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have er : Radial Q e e := .inl rfl
  have rx := m.ray tx
  have gf := p.mark_from_projection pr (p.unit_from_reflection r) ho
  obtain ⟨_,t,gd⟩ := p.grid.cover d
  have fd : Grid Q e f o t d :=
    vertical_axis h ho gf (p.unit_from_reflection r) gd (m.ray td) ▸ gd
  obtain ⟨k,gk⟩ := p.make e e er er
  have ce := p.conj_unit r
  have same := same_of_probe h gk (axis_corner_value h ho gk ce er)
    (vertical_cross_value h ho gf gk ce (p.times_one r er))
  have eq := probe_equal h gk (m.compatible (unit_column h gk) same tx td)
    (axis_corner_value h ho gk ce rx)
    (vertical_cross_value h ho fd gk ce (p.times_one r fd.2.1))
  exact eq.symm ▸ fd

theorem Dilation.product (m : Dilation Q T) (tx : T e x)
    (ry : Radial Q e y) (rz : Radial Q e z) (ty : T y z) : Times Q e f x y z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨d,td⟩ := m.total f
  have gd := m.second h ho tx td
  have gf := p.mark_from_projection pr (p.unit_from_reflection r) ho
  obtain ⟨t,c⟩ := p.conjugate_exists r ry
  have ct := p.conj_involutive r pr h.no_box c
  obtain ⟨k,gk⟩ := p.make e t (.inl rfl) ct.1
  have same := same_of_probe h gk (axis_corner_value h ho gk ct ry)
    (vertical_cross_value h ho gf gk ct (p.one_times ry))
  obtain ⟨_,mult⟩ := p.product_exists r pr gd.2.1 ry
  have eq := probe_equal h gk (m.compatible (unit_column h gk) same ty td)
    (axis_corner_value h ho gk ct rz) (vertical_cross_value h ho gd gk ct mult)
  exact eq.symm ▸ mult

theorem projective_times (x y z : X) : ProjectiveTimes Q e x y z ↔ Times Q e f x y z := by
  constructor
  · rintro ⟨_,ry,rz,_,m,tx,ty⟩
    exact m.product h tx ry rz ty
  · intro mult
    obtain ⟨_,p,r,_,_⟩ := h.ground
    obtain ⟨o,ho⟩ := r.origin
    obtain ⟨_,_,a,b,_⟩ := id mult
    have rx := a.1
    have ry := b.2.1
    have rz := product_axis mult
    have zero := (h.drawing_arithmetic.identities o x ho rx).2.2
    exact ⟨rx,ry,rz,_,scale_dilation h rx,
      ⟨⟨rx,e,o,x,o,p.on_axis (.inl rfl) ho,p.times_one r rx,zero,p.on_axis rx ho⟩,rx⟩,
      ⟨⟨rx,y,o,z,o,p.on_axis ry ho,mult,zero,p.on_axis rz ho⟩,axis_ray h ry rz⟩⟩

#print axioms Dilation
#print axioms ProjectiveTimes
#print axioms scale_dilation
#print axioms vertical_cross_value
#print axioms Dilation.second
#print axioms Dilation.product
#print axioms projective_times
end Concise.NativeIncidenceDiagram.LocalBook.Profile
