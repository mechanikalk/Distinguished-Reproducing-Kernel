import NativeContinuitySymmetryMap

/-! Reflection preserves every positive tolerance. A live fast graph
has a point at each marked index, and comparison of that point with
itself puts it on the radial line. Thus a limit of the graph lies on
the line even if the ball condition is witnessed by equality. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Conjugate)
variable {X : Type} {Q U : X → X → Prop}
variable {e f i j x y z a b d t u v : X}

theorem star_ball (m : Mobile Q e f i) (ht : Positive Q e t) (h : Ball Q e x y t)
    (cx : Conjugate Q e f x u) (cy : Conjugate Q e f y v) : Ball Q e u v t := by
  obtain ⟨g,ge,_,act⟩ := m.panel.moves.conj_map m.panel.reflection
  have r := map_ball m g ge ht h
  rw [act cx,act cy] at r
  exact r

theorem map_live_term (h : Basis.Live Q e U) (mj : Mark Q e j) : ∃ x, U j x := by
  obtain ⟨Y,z,next,emit,atJ⟩ := h
  obtain ⟨y,_,g⟩ := Seed.rec_total (init:=z) (allowed:=fun _ => True)
    (step:=fun _ a b => next a=b) True.intro
    (fun _ _ a _ => ⟨next a,True.intro,rfl⟩) mj
  exact ⟨_,(atJ _ mj _).mpr ⟨y,g,rfl⟩⟩

variable (m : Mobile Q e f i)
include m

private theorem current (mj : Mark Q e j) : Later Q e j j := by
  obtain ⟨o,ho⟩ := m.tests.origin
  exact ⟨o,.zero ho,(m.panel.plus_iff _ _ _).mpr (m.panel.moves.plus_zero mj.radial ho)⟩

theorem map_sample_axis (h : Flow.FastGraph Q e U) (mj : Mark Q e j) (v : U j x) :
    Radial Q e x := by
  obtain ⟨_,_,next⟩ := m.panel.mark_next mj
  have later := current m mj
  obtain ⟨_,_,_,_,sub,_⟩ := h _ _ _ mj mj mj later later x x v v _ next
  exact sub.1

theorem map_end_axis (live : Basis.Live Q e U) (fast : Flow.FastGraph Q e U)
    (h : End Q e U x) : Radial Q e x := by
  have unit : Positive Q e e :=
    ⟨e,e,⟨m.panel.mark_unit,m.tests.unit⟩,⟨m.panel.mark_unit,m.tests.unit⟩,
      (m.panel.times_iff _ _ _).mpr (m.panel.moves.one_times (.inl rfl))⟩
  obtain ⟨j,mj,tail⟩ := h e unit
  obtain ⟨y,val⟩ := map_live_term live mj
  rcases tail j mj (current m mj) y val with eq|⟨_,_,_,_,sub,_⟩
  · exact eq ▸ map_sample_axis m fast mj val
  · exact sub.1

theorem control_star_axis (h : Basis.Control Q e i U x) : Radial Q e x := by
  rcases h with g | ⟨o|rfl,_⟩
  · exact map_end_axis m g.2 g.1.2.1 g.1.2.2
  · exact PencilMoves.zero_axis o
  · exact .inl rfl

#print axioms star_ball
#print axioms map_live_term
#print axioms map_sample_axis
#print axioms map_end_axis
#print axioms control_star_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
