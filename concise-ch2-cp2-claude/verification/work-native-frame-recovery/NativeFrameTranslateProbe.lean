import NativeFramePairing
import NativeFrameRays

/-! A total relation with neutral origin and compatible radial tests
has only one possible sum row. The two axis tests force a sum of points
on opposite coordinate axes. The corner then reads addition on both axes. -/
set_option genInjectivity false
set_option maxHeartbeats 3400000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Pairing Same Plus AddPoint)
open PencilMoves (gram_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {T : X → X → X → Prop}
variable {e f i o x y z u v w a b c d k : X}

structure ProbeSum (Q : X → X → Prop) (T : X → X → X → Prop) : Prop where
  total : ∀ x y, ∃ z, T x y z
  zero : ∀ {o}, Origin Q o → ∀ x, T o x x ∧ T x o x
  compatible : ∀ {k x u y v z w}, ¬ Origin Q k → Same Q k x u → Same Q k y v →
    T x y z → T u v w → Same Q k z w

theorem point_probe_sum (h : Three Q e f i) : ProbeSum Q (AddPoint Q e f) := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  exact ⟨p.point_add r,fun ho x => ⟨p.point_zero ho x,p.point_comm r (p.point_zero ho x)⟩,
    same_translate h⟩

namespace ProbeSum
variable (h : Three Q e f i)
include h

private theorem second_nonzero : ¬ Origin Q f := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  intro zero
  have ne := p.unit_from_reflection r
  exact ne ((p.point_labels r (p.on_axis (zero_axis zero) zero)
    (p.mark_from_projection t ne zero)).2 ▸ zero)

private theorem corner_nonzero (gk : Grid Q e f e e k) : ¬ Origin Q k := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  intro zero
  exact p.unit_from_reflection r ((p.point_labels r (p.on_axis (zero_axis zero) zero) gk).1 ▸ zero)

private theorem corner_value (gk : Grid Q e f e e k) (gx : Grid Q e f a b x)
    (add : Plus Q e f a b c) : Pairing Q e f x k c := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  exact ⟨_,_,_,_,_,_,_,_,gx,gk,p.conj_unit r,p.conj_unit r,
    p.times_one r gx.1,p.times_one r gx.2.1,add⟩

variable (s : ProbeSum Q T)
include s

private theorem compare (nk : ¬ Origin Q k) (az : T x y z) (aw : T u v w)
    (px : Pairing Q e f x k a) (pu : Pairing Q e f u k a)
    (py : Pairing Q e f y k b) (pv : Pairing Q e f v k b)
    (pz : Pairing Q e f z k c) (pw : Pairing Q e f w k d) : c=d :=
  probe_rows_equal h (s.compatible nk (same_of_probe_rows h nk px pu)
    (same_of_probe_rows h nk py pv) az aw) pz pw

private theorem mixed (ho : Origin Q o) (gx : Grid Q e f a o x)
    (gy : Grid Q e f o b y) (az : T x y z) : Grid Q e f a b z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,_,gz⟩ := p.grid.cover z
  have go := p.on_axis (zero_axis (e:=e) ho) ho
  obtain rfl := s.compare h (p.unit_from_reflection r) az (s.zero ho x).2
    (pair_first h gx) (pair_first h gx) (pair_first h gy) (pair_first h go)
    (pair_first h gz) (pair_first h gx)
  obtain rfl := s.compare h (second_nonzero h) az (s.zero ho y).1
    (pair_second h gx) (pair_second h go) (pair_second h gy) (pair_second h gy)
    (pair_second h gz) (pair_second h gy)
  exact gz

theorem diagonal (gk : Grid Q e f e e k) (az : T x y z)
    (px : Pairing Q e f x k a) (py : Pairing Q e f y k b)
    (pz : Pairing Q e f z k c) : Plus Q e f a b c := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have ga := p.on_axis (gram_axis px) ho
  obtain ⟨v,gv⟩ := p.make _ _ (zero_axis ho) (gram_axis py)
  obtain ⟨w,aw⟩ := s.total a v
  have gw := s.mixed h ho ga gv aw
  obtain ⟨_,add⟩ := p.sum_exists ho ga.1 gv.2.1
  have pa := corner_value h gk ga (p.plus_zero ga.1 ho)
  have pv := corner_value h gk gv (p.commute ho (p.plus_zero gv.2.1 ho))
  exact (s.compare h (corner_nonzero h gk) aw az pa px pv py (corner_value h gk gw add) pz) ▸ add

private theorem first (ho : Origin Q o) (gk : Grid Q e f e e k) (az : T x y z)
    (px : Pairing Q e f x e a) (py : Pairing Q e f y e b) (pz : Pairing Q e f z e c) :
    Plus Q e f a b c := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  have ga := p.on_axis (gram_axis px) ho
  have gb := p.on_axis (gram_axis py) ho
  have go := p.on_axis (zero_axis (e:=e) ho) ho
  obtain ⟨w,aw⟩ := s.total a b
  obtain ⟨_,_,gw⟩ := p.grid.cover w
  obtain rfl := s.compare h (second_nonzero h) aw (s.zero ho a).2
    (pair_second h ga) (pair_second h ga) (pair_second h gb) (pair_second h go)
    (pair_second h gw) (pair_second h ga)
  obtain rfl := s.compare h (p.unit_from_reflection r) aw az
    (pair_first h ga) px (pair_first h gb) py (pair_first h gw) pz
  exact s.diagonal h gk aw (corner_value h gk ga (p.plus_zero ga.1 ho))
    (corner_value h gk gb (p.plus_zero gb.1 ho)) (corner_value h gk gw (p.plus_zero gw.1 ho))

private theorem second (ho : Origin Q o) (gk : Grid Q e f e e k) (az : T x y z)
    (px : Pairing Q e f x f a) (py : Pairing Q e f y f b) (pz : Pairing Q e f z f c) :
    Plus Q e f a b c := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨u,gu⟩ := p.make _ _ (zero_axis ho) (gram_axis px)
  obtain ⟨v,gv⟩ := p.make _ _ (zero_axis ho) (gram_axis py)
  have go := p.on_axis (zero_axis (e:=e) ho) ho
  obtain ⟨w,aw⟩ := s.total u v
  obtain ⟨j,_,gw⟩ := p.grid.cover w
  have zero := s.compare h (p.unit_from_reflection r) aw (s.zero ho u).2
    (pair_first h gu) (pair_first h gu) (pair_first h gv) (pair_first h go)
    (pair_first h gw) (pair_first h gu)
  subst j
  obtain rfl := s.compare h (second_nonzero h) aw az
    (pair_second h gu) px (pair_second h gv) py (pair_second h gw) pz
  have value {m n : X} (g : Grid Q e f o m n) : Pairing Q e f n k m :=
    corner_value h gk g (p.commute ho (p.plus_zero g.2.1 ho))
  exact s.diagonal h gk aw (value gu) (value gv) (value gw)

theorem determines (az : T x y z) : AddPoint Q e f x y z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨k,gk⟩ := p.make e e (.inl rfl) (.inl rfl)
  obtain ⟨_,_,gx⟩ := p.grid.cover x
  obtain ⟨_,_,gy⟩ := p.grid.cover y
  obtain ⟨_,_,gz⟩ := p.grid.cover z
  exact ⟨_,_,_,_,_,_,gx,gy,
    s.first h ho gk az (pair_first h gx) (pair_first h gy) (pair_first h gz),
    s.second h ho gk az (pair_second h gx) (pair_second h gy) (pair_second h gz),gz⟩

theorem rows {V : X → X → X → Prop} (t : ProbeSum Q V) (az : T x y z) (aw : V x y w) :
    SameRow Q z w := by
  obtain ⟨_,p,r,t',_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,_,_,_,gx,gy,ax,ay,gz⟩ := s.determines h az
  obtain ⟨_,_,_,_,_,_,ux,uy,bx,by',gw⟩ := t.determines h aw
  obtain ⟨rfl,rfl⟩ := p.point_labels r gx ux
  obtain ⟨rfl,rfl⟩ := p.point_labels r gy uy
  exact (p.row_labels r t' h.no_box gz gw).mpr ⟨p.single ho ax bx,p.single ho ay by'⟩

end ProbeSum

/-- The largest total relation having the two origin laws and preserving
all nonzero probe comparisons. Its definition has no marked points. -/
def IntrinsicSum (Q : X → X → Prop) (x y z : X) :=
  ∃ T, ProbeSum Q T ∧ T x y z

theorem intrinsic_sum (h : Three Q e f i) (x y z : X) :
    AddPoint Q e f x y z ↔ IntrinsicSum Q x y z :=
  ⟨fun az => ⟨_,point_probe_sum h,az⟩,fun ⟨_,s,az⟩ => s.determines h az⟩

theorem intrinsic_probe_sum (h : Three Q e f i) : ProbeSum Q (IntrinsicSum Q) := by
  have s := point_probe_sum h
  exact ⟨fun x y => (s.total x y).imp fun _ az => (intrinsic_sum h _ _ _).mp az,
    fun ho x => ⟨(intrinsic_sum h _ _ _).mp (s.zero ho x).1,
      (intrinsic_sum h _ _ _).mp (s.zero ho x).2⟩,
    fun nk sx sy g k => s.compatible nk sx sy ((intrinsic_sum h _ _ _).mpr g)
      ((intrinsic_sum h _ _ _).mpr k)⟩

theorem point_sum_agreement (h : Three Q e f i) (l : Three Q a b c) (x y z : X) :
    AddPoint Q e f x y z ↔ AddPoint Q a b x y z :=
  (intrinsic_sum h _ _ _).trans (intrinsic_sum l _ _ _).symm

#print axioms point_probe_sum
#print axioms ProbeSum.diagonal
#print axioms ProbeSum.determines
#print axioms ProbeSum.rows
#print axioms intrinsic_sum
#print axioms intrinsic_probe_sum
#print axioms point_sum_agreement
end Concise.NativeIncidenceDiagram.LocalBook.Profile
