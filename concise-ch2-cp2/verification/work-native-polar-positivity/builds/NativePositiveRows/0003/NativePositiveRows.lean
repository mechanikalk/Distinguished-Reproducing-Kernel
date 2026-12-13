import NativePositiveGram

/-! Each incidence row has a canonical name consisting of two radial
points. The metric on names takes scalar values on the original radial.
Representatives are bound inside propositions. All the readouts agree
for every representative, and equality of names is decidable as a
propositional alternative. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Grid Pairing Plus Inverse Times Conjugate)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b q t : X} {s : Bool}

structure RowPoint (Q : X → X → Prop) (e : X) where
  first : X
  second : X
  fst_axis : Radial Q e first
  snd_axis : Radial Q e second

namespace RowPoint
variable {u v : RowPoint Q e}

def Rep (f : X) (u : RowPoint Q e) (x : X) := Grid Q e f u.first u.second x

def Edge (f : X) (u v : RowPoint Q e) := ∃ x y, Rep f u x ∧ Rep f v y ∧ Q x y

def Zero (u : RowPoint Q e) := Origin Q u.first ∧ Origin Q u.second

def Pair (f : X) (u v : RowPoint Q e) (z : X) :=
  ∃ x y, Rep f u x ∧ Rep f v y ∧ Pairing Q e f x y z

def Domain (f : X) (s : Bool) (u v : RowPoint Q e) :=
  ∃ x y, Rep f u x ∧ Rep f v y ∧ MetricDomain Q e f s x y

def Value (f : X) (s : Bool) (u v : RowPoint Q e) (q t : X) :=
  ∃ x y, Rep f u x ∧ Rep f v y ∧ Metric Q e f s x y q t

def Quad (f : X) (s : Bool) (u v : RowPoint Q e) (q : X) := ∃ t, Value f s u v q t

def Spr (f : X) (s : Bool) (u v : RowPoint Q e) (t : X) := ∃ q, Value f s u v q t

theorem equal (h : u.first=v.first) (k : u.second=v.second) : u=v := by
  cases u
  cases v
  cases h
  cases k
  rfl

structure MetricLaws (Q : X → X → Prop) (e f : X) : Prop where
  name : ∀ x, ∃ u : RowPoint Q e, Rep f u x ∧ ∀ v, Rep f v x → v=u
  onto : ∀ u : RowPoint Q e, ∃ x, Rep f u x
  equality : ∀ u v : RowPoint Q e, u=v ∨ u≠v
  extensional : ∀ u v : RowPoint Q e, (∀ w, Edge f u w ↔ Edge f v w) ↔ u=v
  pairing : ∀ u v : RowPoint Q e, ∃ z, Pair f u v z ∧ ∀ w, Pair f u v w → w=z
  anisotropy : ∀ (u : RowPoint Q e) z, Pair f u u z → (Origin Q z ↔ Zero u)
  inverse : ∀ x, Radial Q e x → (¬ Origin Q x ↔
    ∃ y, Inverse Q e f x y ∧ Times Q e f x y e ∧ Times Q e f y x e ∧
      ∀ z, Inverse Q e f x z → z=y)
  compact : ∀ u v : RowPoint Q e, Domain f true u v
  hyperbolic : ∀ u v : RowPoint Q e, Domain f false u v ↔ ¬ Pair f u u e ∧ ¬ Pair f v v e
  boundary : ∀ u v : RowPoint Q e, Rep f u e → ¬ Domain f false u v
  domain : ∀ s (u v : RowPoint Q e), Domain f s u v ↔ ∃ q t, Value f s u v q t
  unique : ∀ s (u v : RowPoint Q e) q t, Value f s u v q t →
    (∀ z, Quad f s u v z ↔ z=q) ∧ (∀ z, Spr f s u v z ↔ z=t)
  normalized : ∀ s (u v : RowPoint Q e) q t, Value f s u v q t →
    Conjugate Q e f q q ∧ Conjugate Q e f t t ∧ Plus Q e f q t e
  symmetric : ∀ s (u v : RowPoint Q e) q t, Value f s u v q t ↔ Value f s v u q t
  separates : ∀ (u v : RowPoint Q e) q, Quad f true u v q → (Origin Q q ↔ u=v)
  incident : ∀ (u v : RowPoint Q e) t, Spr f true u v t → (Origin Q t ↔ Edge f u v)
  pole : ∀ (u v : RowPoint Q e) t, Spr f false u v t → (Origin Q t ↔ Pair f u v e)

#print axioms equal
#print axioms MetricLaws
end RowPoint

namespace LocalBook.Three
open RowPoint (Rep Zero Pair Domain Value Quad Spr)
variable {u v : RowPoint Q e} (h : Three Q e f i)
include h

theorem row_name (x : X) : ∃ u : RowPoint Q e, Rep f u x ∧ ∀ v, Rep f v x → v=u := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨a,b,g⟩ := p.grid.cover x
  refine ⟨⟨a,b,g.1,g.2.1⟩,g,?_⟩
  intro v hv
  have eq := p.point_labels r hv g
  exact RowPoint.equal eq.1 eq.2

theorem row_onto (u : RowPoint Q e) : ∃ x, Rep f u x :=
  h.ground.2.moves.make _ _ u.fst_axis u.snd_axis

theorem row_alternative (u v : RowPoint Q e) : u=v ∨ u≠v := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  rcases p.axis_split r u.fst_axis v.fst_axis with a|a
  · rcases p.axis_split r u.snd_axis v.snd_axis with b|b
    · exact .inl (RowPoint.equal a b)
    · exact .inr (fun g => b (congrArg RowPoint.second g))
  · exact .inr (fun g => a (congrArg RowPoint.first g))

theorem row_stable : StableEquality (RowPoint Q e) :=
  fun u v eq => (h.row_alternative u v).resolve_right eq

theorem row_equal (gx : Rep f u x) (gy : Rep f v y) : SameRow Q x y ↔ u=v := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  apply (p.row_labels r pr h.no_box gx gy).trans
  exact ⟨fun ab => RowPoint.equal ab.1 ab.2,fun eq =>
    ⟨congrArg RowPoint.first eq,congrArg RowPoint.second eq⟩⟩

theorem row_edge (gx : Rep f u x) (gy : Rep f v y) : RowPoint.Edge f u v ↔ Q x y := by
  refine ⟨?_,fun hit => ⟨x,y,gx,gy,hit⟩⟩
  rintro ⟨a,b,ga,gb,hit⟩
  have ex := (h.row_equal ga gx).mpr rfl
  have ey := (h.row_equal gb gy).mpr rfl
  exact (h.symmetric _ _).mp ((ey x).mp ((h.symmetric _ _).mp ((ex b).mp hit)))

theorem row_extensional (u v : RowPoint Q e) : (∀ w, RowPoint.Edge f u w ↔ RowPoint.Edge f v w) ↔ u=v := by
  refine ⟨?_,fun eq => eq ▸ fun _ => Iff.rfl⟩
  obtain ⟨x,gx⟩ := h.row_onto u
  obtain ⟨y,gy⟩ := h.row_onto v
  intro t
  apply (h.row_equal gx gy).mp
  intro z
  obtain ⟨w,gw,_⟩ := h.row_name z
  exact (h.row_edge gx gw).symm.trans ((t w).trans (h.row_edge gy gw))

theorem row_zero (gx : Rep f u x) : Zero u ↔ Origin Q x := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  constructor
  · rintro ⟨a,b⟩
    exact (p.grid.strip _ _ _ b gx).symm ▸ a
  · intro hx
    have eq := p.point_labels r gx (p.on_axis (PencilMoves.zero_axis hx) hx)
    exact ⟨eq.1.symm ▸ hx,eq.2.symm ▸ hx⟩

private theorem change_pair (gx : Rep f u x) (gy : Rep f v y)
    (ga : Rep f u a) (gb : Rep f v b) (hz : Pairing Q e f x y z) : Pairing Q e f a b z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,_,_,_,_,_,_,_,jx,jy,k⟩ := hz
  obtain ⟨rfl,rfl⟩ := p.point_labels r gx jx
  obtain ⟨rfl,rfl⟩ := p.point_labels r gy jy
  exact ⟨_,_,_,_,_,_,_,_,ga,gb,k⟩

theorem row_pair (gx : Rep f u x) (gy : Rep f v y) : Pair f u v z ↔ Pairing Q e f x y z :=
  ⟨fun ⟨_,_,ga,gb,hp⟩ => h.change_pair ga gb gx gy hp,fun hp => ⟨_,_,gx,gy,hp⟩⟩

private theorem change_form (gx : Rep f u x) (gy : Rep f v y)
    (ga : Rep f u a) (gb : Rep f v b) (hs : SignedForm Q e f s x y z) :
    SignedForm Q e f s a b z := by
  obtain ⟨j,hp,m⟩ := hs
  exact ⟨j,h.change_pair gx gy ga gb hp,m⟩

private theorem change_denom (gx : Rep f u x) (gy : Rep f v y)
    (ga : Rep f u a) (gb : Rep f v b) (hd : Denominator Q e f s x y z) :
    Denominator Q e f s a b z := by
  obtain ⟨_,ha,_,hb,m⟩ := hd
  exact ⟨_,h.change_form gx gx ga ga ha,_,h.change_form gy gy gb gb hb,m⟩

theorem row_domain (gx : Rep f u x) (gy : Rep f v y) :
    Domain f s u v ↔ MetricDomain Q e f s x y := by
  refine ⟨?_,fun hd => ⟨_,_,gx,gy,hd⟩⟩
  rintro ⟨_,_,ga,gb,_,hd,ho⟩
  exact ⟨_,h.change_denom ga gb gx gy hd,ho⟩

theorem row_value (gx : Rep f u x) (gy : Rep f v y) :
    Value f s u v q t ↔ Metric Q e f s x y q t := by
  refine ⟨?_,fun m => ⟨_,_,gx,gy,m⟩⟩
  rintro ⟨_,_,ga,gb,_,hd,_,inv,_,hs,k⟩
  exact ⟨_,h.change_denom ga gb gx gy hd,_,inv,_,h.change_form ga gb gx gy hs,k⟩

theorem row_quadrance (gx : Rep f u x) (gy : Rep f v y) :
    Quad f s u v q ↔ Quadrance Q e f s x y q :=
  ⟨fun ⟨_,m⟩ => ⟨_,(h.row_value gx gy).mp m⟩,fun ⟨_,m⟩ => ⟨_,(h.row_value gx gy).mpr m⟩⟩

theorem row_spread (gx : Rep f u x) (gy : Rep f v y) :
    Spr f s u v t ↔ Spread Q e f s x y t :=
  ⟨fun ⟨_,m⟩ => ⟨_,(h.row_value gx gy).mp m⟩,fun ⟨_,m⟩ => ⟨_,(h.row_value gx gy).mpr m⟩⟩

theorem row_laws_iff : RowPoint.MetricLaws Q e f ↔ (∀ x, ¬ Q x x) := by
  constructor
  · intro g
    apply h.no_loop_of_compact
    intro j k
    obtain ⟨_,gj,_⟩ := h.row_name j
    obtain ⟨_,gk,_⟩ := h.row_name k
    exact (h.row_domain gj gk).mp (g.compact _ _)
  intro clean
  have m := h.mixed_metric
  refine ⟨h.row_name,h.row_onto,h.row_alternative,h.row_extensional,?_,?_,m.inverse,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro u v
    obtain ⟨x,gx⟩ := h.row_onto u
    obtain ⟨y,gy⟩ := h.row_onto v
    obtain ⟨j,hj,uniq⟩ := m.pairing x y
    exact ⟨j,(h.row_pair gx gy).mpr hj,fun _ hw => uniq _ ((h.row_pair gx gy).mp hw)⟩
  · intro u z hz
    obtain ⟨x,gx⟩ := h.row_onto u
    exact (h.definite_of_no_loop clean ((h.row_pair gx gx).mp hz)).trans (h.row_zero gx).symm
  · intro u v
    obtain ⟨x,gx⟩ := h.row_onto u
    obtain ⟨y,gy⟩ := h.row_onto v
    exact (h.row_domain gx gy).mpr (h.compact_of_no_loop clean x y)
  · intro u v
    obtain ⟨x,gx⟩ := h.row_onto u
    obtain ⟨y,gy⟩ := h.row_onto v
    apply (h.row_domain gx gy).trans
    apply (h.hyperbolic_domain x y).trans
    exact ⟨fun ⟨a,b⟩ => ⟨fun t => a ((h.row_pair gx gx).mp t),
        fun t => b ((h.row_pair gy gy).mp t)⟩,
      fun ⟨a,b⟩ => ⟨fun t => a ((h.row_pair gx gx).mpr t),
        fun t => b ((h.row_pair gy gy).mpr t)⟩⟩
  · intro u v gu
    obtain ⟨y,gy⟩ := h.row_onto v
    exact fun d => m.boundary y ((h.row_domain gu gy).mp d)
  · intro s u v
    obtain ⟨x,gx⟩ := h.row_onto u
    obtain ⟨y,gy⟩ := h.row_onto v
    apply (h.row_domain gx gy).trans
    apply (m.domain s x y).trans
    exact ⟨fun ⟨_,_,k⟩ => ⟨_,_,(h.row_value gx gy).mpr k⟩,
      fun ⟨_,_,k⟩ => ⟨_,_,(h.row_value gx gy).mp k⟩⟩
  · intro s u v q t k
    obtain ⟨x,gx⟩ := h.row_onto u
    obtain ⟨y,gy⟩ := h.row_onto v
    obtain ⟨a,b⟩ := m.unique s x y q t ((h.row_value gx gy).mp k)
    exact ⟨fun j => (h.row_quadrance gx gy).trans (a j),fun j => (h.row_spread gx gy).trans (b j)⟩
  · rintro s u v q t ⟨_,_,_,_,k⟩
    exact h.normalized k
  · intro s u v q t
    constructor <;> rintro ⟨_,_,gx,gy,k⟩ <;> exact ⟨_,_,gy,gx,h.reverse_metric k⟩
  · intro u v q g
    obtain ⟨x,gx⟩ := h.row_onto u
    obtain ⟨y,gy⟩ := h.row_onto v
    exact (h.quadrance_row clean ((h.row_quadrance gx gy).mp g)).trans (h.row_equal gx gy)
  · intro u v t g
    obtain ⟨x,gx⟩ := h.row_onto u
    obtain ⟨y,gy⟩ := h.row_onto v
    exact (h.incident x y t ((h.row_spread gx gy).mp g)).trans (h.row_edge gx gy).symm
  · intro u v t g
    obtain ⟨x,gx⟩ := h.row_onto u
    obtain ⟨y,gy⟩ := h.row_onto v
    exact (h.negative_spread ((h.row_spread gx gy).mp g)).trans (h.row_pair gx gy).symm

#print axioms row_name
#print axioms row_onto
#print axioms row_alternative
#print axioms row_stable
#print axioms row_equal
#print axioms row_edge
#print axioms row_extensional
#print axioms row_zero
#print axioms row_pair
#print axioms row_domain
#print axioms row_value
#print axioms row_quadrance
#print axioms row_spread
#print axioms row_laws_iff
end LocalBook.Three
end Concise.NativeIncidenceDiagram
