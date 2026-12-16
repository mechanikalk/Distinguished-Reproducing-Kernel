import NativeDirectionDual

/-! The first column of motions covers every direction. Projection
handles nonvertical points. Moving the corner into the axis makes the
vertical direction visible to a second column test. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Corner Same)
open PencilMoves (zero_axis)
variable {X : Type} {Q S : X → X → Prop} {e f i a b c d k u x y z o : X}

theorem chain (h : Bridge Q Q S) (s : S x y) (r : ReachesLine Q e y) :
    ReachesLine Q e x := by
  obtain ⟨T,z,g,t,rz⟩ := r
  refine ⟨fun a c => ∃ b, S a b ∧ T b c,z,⟨?_,?_,?_⟩,⟨y,s,t⟩,rz⟩
  · intro a
    obtain ⟨b,l⟩ := h.left a
    obtain ⟨c,r⟩ := g.left b
    exact ⟨c,b,l,r⟩
  · intro c
    obtain ⟨b,r⟩ := g.right c
    obtain ⟨a,l⟩ := h.right b
    exact ⟨a,b,l,r⟩
  · rintro _ _ _ _ ⟨_,l,r⟩ ⟨_,m,n⟩
    exact (h.edge l m).trans (g.edge r n)

theorem on_axis (rx : Radial Q e x) : ReachesLine Q e x := by
  refine ⟨Eq,x,⟨fun t => ⟨t,rfl⟩,fun t => ⟨t,rfl⟩,?_⟩,rfl,rx⟩
  rintro _ _ _ _ rfl rfl
  exact Iff.rfl

variable (p : Seed.Incidence Q e f) (m : Movements Q e)
include p m

theorem mirror_at_zero (mirror : MirrorAt Q e f) (ho : Origin Q o) : Reflection Q e f o := by
  obtain ⟨r,re,rf,h⟩ := mirror
  have g := moves p m
  refine ⟨r,re,rf,⟨o,ho,?_⟩,h⟩
  rw [g.zero_unique ((r.origin o).mp ho) ho]
  exact g.plus_zero (zero_axis ho) ho

variable (r : Reflection Q e f i)
include r

theorem shared_axis (rx : Radial Q e x) (ry : Radial Q e y) : Radial Q x y := by
  have q := moves p m
  rcases q.axis_split r rx ry with eq|ne
  · exact .inl eq
  right
  rintro ⟨w,hx,hy⟩
  obtain ⟨_,_,gw⟩ := p.cover w
  exact ne (q.radial_neighbor r p.rays gw.1 rx ry
    ((gw.2.2.1 _ rx).mpr ((p.reverse w _ (.inl rx)).mpr hx))
    ((gw.2.2.1 _ ry).mpr ((p.reverse w _ (.inl ry)).mpr hy)))

theorem extend_axis (ry : Radial Q e y) (ny : ¬ Origin Q y) (rx : Radial Q y x) :
    Radial Q e x := by
  obtain ⟨_,ho⟩ := p.origin
  obtain ⟨_,_,gx⟩ := p.cover x
  have gy := p.axis ho ry
  obtain ⟨_,_,_,_,height⟩ := p.projection _ _ _ _ gy (fun h => ny h.1) gx.1
  have eq := (height _ _ _ gy gx (swap_radial rx)).trans
    (height _ _ _ gy (p.axis ho gx.1) (shared_axis p m r gx.1 ry)).symm
  exact (p.strip _ _ _ (eq.symm ▸ ho) gx).symm ▸ gx.1

theorem project_column (s : Sweep Q e) (gx : Grid Q e f a b x) (na : ¬ Origin Q a) :
    ReachesLine Q e x := by
  obtain ⟨u,_,gu,rx,_⟩ := p.projection _ _ _ e gx (fun h => na h.1) (.inl rfl)
  obtain ⟨S,y,g,t,ry⟩ := s u gu.2.2.1
  have ny : ¬ Origin Q y := by
    intro hy
    obtain ⟨_,rv,ev⟩ := (moves p m).radial_hit r p.projection (.inl rfl) p.unit
    exact (g.origin t).mpr hy _ ((gu.2.2.1 _ rv).mp ev)
  obtain ⟨z,sz,_,rz⟩ := g.ray t rx
  exact ⟨S,z,g,sz,extend_axis p m r ry ny rz⟩

theorem corner_separates (ck : Corner Q e f k) (g : Bridge Q Q S)
    (sk : S k u) (ru : Radial Q e u) (sx : S x y)
    (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (ha : Origin Q a) (hc : Origin Q c) : Origin Q x := by
  have nu : ¬ Origin Q u := fun hu => p.nonzero ck ((g.origin sk).mpr hu)
  obtain ⟨v,sv⟩ := g.left a
  have hv := (g.origin sv).mp ha
  have eq : Same Q u y v := by
    intro t rt
    have re := extend_axis p m r ru nu rt
    exact ⟨fun h => False.elim (hc _ ((gy.2.2.1 _ re).mpr h)),fun h => False.elim (hv _ h)⟩
  have same := g.flip.same sk sx sv eq
  have zero := p.corner_unique m ck gx.2.1 gx.1 (link (p.corner_axis m ha ck gx) same)
  exact (p.strip _ _ _ (zero.symm ▸ ha) gx).symm ▸ ha

omit r in
theorem column_transitive (mirror : MirrorAt Q e f) (s : Sweep Q e) : Direction.Transitive Q e := by
  obtain ⟨_,ho⟩ := p.origin
  have refl := mirror_at_zero p m mirror ho
  intro x
  obtain ⟨_,_,gx⟩ := p.cover x
  rcases (moves p m).origin_split refl gx.1 with ha|na
  · obtain ⟨k,ck⟩ := p.corner
    obtain ⟨_,_,g,sk,ru⟩ := s k ck.1
    obtain ⟨y,sy⟩ := g.left x
    obtain ⟨_,_,gy⟩ := p.cover y
    rcases (moves p m).origin_split refl gy.1 with hc|nc
    · exact on_axis (zero_axis (corner_separates p m refl ck g sk ru sy gx gy ha hc))
    · exact chain g sy (project_column p m refl s gy nc)
  · exact project_column p m refl s gx na

omit p m r in
theorem column_iff : PlaneData Q e f ↔
    Seed.Incidence Q e f ∧ Movements Q e ∧ MirrorAt Q e f ∧ Thin Q ∧ Sweep Q e := by
  constructor
  · intro h
    exact ⟨h.tests,h.motion,h.mirror,h.directions.thin h.tests h.motion,
      fun x _ => h.directions.transitive x⟩
  · rintro ⟨test,mov,mir,thin,s⟩
    obtain ⟨o,ho⟩ := test.origin
    have h : Mobile Q e f o :=
      ⟨test,mov,mirror_at_zero test mov mir ho,column_transitive test mov mir s,thin⟩
    exact h.plane

#print axioms chain
#print axioms on_axis
#print axioms mirror_at_zero
#print axioms shared_axis
#print axioms extend_axis
#print axioms project_column
#print axioms corner_separates
#print axioms column_transitive
#print axioms column_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
