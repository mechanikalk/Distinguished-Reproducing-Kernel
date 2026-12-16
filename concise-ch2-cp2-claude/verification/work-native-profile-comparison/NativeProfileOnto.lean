import NativeProfileComparison

/-! For a one-sided inclusion the missing rows need only be tested on
the reached part of the target axis. The polar of a missing coordinate
would be missing too. The edge test rules this out. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X Y Z : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {S : Z → Z → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y} {j k m : Z}
variable {t s : GaussianTerm}


def Arrivals (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop) (a b c : Y) :=
  ∀ p, Radial R a p → PointReached R a b c p → ∃ x, Link Q e f i R a b c x p

theorem Covers.axis_point (d : Covers Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) (g : Link Q e f i R a b c x p) : Matches Q e f i x R a b c p := by
  obtain ⟨o,ho⟩ := h.ground.2.reflection.origin
  obtain ⟨v,hv⟩ := k.ground.2.reflection.origin
  have zero := d.draw h k (t:=.zero) (x:=o) (p:=v) ho hv
  exact ⟨x,o,p,v,h.ground.2.moves.on_axis g.1 ho,k.ground.2.moves.on_axis g.2.1 hv,
    g.2.2,zero.2.2⟩

theorem Covers.axis_incident (d : Covers Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) (g : Link Q e f i R a b c x p)
    (l : Link Q e f i R a b c y q) : Q x y ↔ R p q :=
  d.incident h k (d.axis_point h k g) (d.axis_point h k l)

theorem Covers.onto_axis (d : Covers Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) (arrive : Arrivals Q e f i R a b c) (p : Y) (rp : Radial R a p) :
    ∃ x, Link Q e f i R a b c x p := by
  obtain ⟨_,m,s,t,_⟩ := h.ground
  obtain ⟨_,M,S,T,limit⟩ := k.ground
  rcases M.origin_split S rp with op|np
  · obtain ⟨o,ho⟩ := s.origin
    exact ⟨o,d.draw h k (t:=.zero) ho op⟩
  obtain ⟨q,rq,hit⟩ := M.radial_hit S T rp np
  rcases limit.hit p q rp rq hit with first|second
  · exact arrive p rp first
  obtain ⟨x,g⟩ := arrive q rq second
  have reverse := M.grid.reverse _ _ rq hit
  have nz : ¬ Origin Q x := fun ox => g.2.2.1.mp ox p reverse
  obtain ⟨y,ry,xy⟩ := m.radial_hit s t g.1 nz
  obtain ⟨r,l⟩ := d.total h y ry
  have eq := polar_single k rq l.2.1 rp ((d.axis_incident h k g l).mp xy) reverse
  exact ⟨y,eq ▸ l⟩

theorem Covers.arrivals_iff (d : Covers Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) : Arrivals Q e f i R a b c ↔ Covers R a b c Q e f i := by
  constructor
  · intro arrive
    have right (y : Y) : ∃ x, Matches Q e f i x R a b c y := by
      obtain ⟨p,q,gy⟩ := k.ground.2.moves.grid.cover y
      obtain ⟨u,lu⟩ := d.onto_axis h k arrive p gy.1
      obtain ⟨v,lv⟩ := d.onto_axis h k arrive q gy.2.1
      obtain ⟨x,gx⟩ := h.ground.2.moves.make u v lu.1 lv.1
      exact ⟨x,u,v,p,q,gx,gy,lu.2.2,lv.2.2⟩
    have all : Compares Q e f i R a b c (Correspond Q e f i R a b c) :=
      ⟨⟨d.point h k,right,fun g l => d.incident h k g l⟩,d.marks h k⟩
    exact all.flip.covers k h
  · intro rev p rp _
    obtain ⟨x,g⟩ := rev.total k p rp
    exact ⟨x,g.flip⟩

/-- One-way inclusion of the ordinary windows at reached target points
is enough. No polar tests or comparisons of whole profiles in this test. -/
theorem Covers.onto_iff (d : Covers Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) :
    Covers R a b c Q e f i ↔ ∀ p, Radial R a p → PointReached R a b c p →
      ∃ x, Radial Q e x ∧ ∀ t s, Window R a b c p t s → Window Q e f i x t s := by
  apply (d.arrivals_iff h k).symm.trans
  constructor
  · intro arrive p rp reached
    obtain ⟨x,g⟩ := arrive p rp reached
    exact ⟨x,g.1,fun t s => (g.2.2.2.1 t s).mpr⟩
  · intro enough p rp reached
    obtain ⟨x,rx,obs⟩ := enough p rp reached
    obtain ⟨q,g⟩ := d.total h x rx
    have eq := reached_equal k reached (y:=q)
      (fun t s w => (g.2.2.2.1 t s).mp (obs t s w))
    exact ⟨x,eq.symm ▸ g⟩

#print axioms Covers.axis_incident
#print axioms Covers.onto_axis
#print axioms Covers.arrivals_iff
#print axioms Covers.onto_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile
