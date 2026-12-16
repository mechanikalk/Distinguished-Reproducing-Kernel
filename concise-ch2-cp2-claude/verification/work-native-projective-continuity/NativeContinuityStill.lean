import NativeContinuityEstimate
import NativeContinuitySymmetry

/-! Closing the identity slice forces uniqueness of ends. Separation
already follows from testing just the graph constantly at the origin.
Its possible ends are exactly the points within every positive bound. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball End Later SquareNorm)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q U : X → X → Prop}
variable {e f i o x y a b t : X}

private theorem still_later (p : ReciprocalPanel Q e f i) (mj : Mark Q e x) :
    Later Q e x x := by
  obtain ⟨o,ho⟩ := p.incidence.origin
  exact ⟨o,.zero ho,(p.plus_iff _ _ _).mpr (p.moves.plus_zero mj.radial ho)⟩

theorem panel_limits_one_end (p : ReciprocalPanel Q e f i) (l : Basis.SelectedLimits Q e f i) :
    OneEnd Q e i := by
  intro U x y first last
  obtain ⟨o,ho⟩ := p.incidence.origin
  have zero : Basis.Control Q e i (fun _ a => a=o) o := .inr ⟨.inl ho,fun _ _ _ => Iff.rfl⟩
  have one : Basis.Control Q e i (fun _ a => a=e) e := .inr ⟨.inr rfl,fun _ _ _ => Iff.rfl⟩
  have g : Slice Q e f x o e e o y := by
    apply l.closed (identityRelabel Q) rfl (.inl first) zero one one zero (.inl last)
    intro j mj
    obtain ⟨z,uz⟩ := map_live_term first.2 mj
    obtain ⟨_,_,next⟩ := p.mark_next mj
    have same := still_later p mj
    obtain ⟨_,_,_,_,sub,_⟩ := first.1.2.1 j j j mj mj mj same same z z uz uz _ next
    exact ⟨z,o,e,e,o,z,uz,rfl,rfl,rfl,rfl,uz,p.slice.mpr
      ⟨p.moves.conj_unit p.reflection,p.moves.times_one p.reflection (zero_axis ho),
        p.moves.plus_zero sub.1 ho⟩⟩
  have add := (p.slice.mp g).2.2
  exact p.moves.single ho (p.moves.plus_zero ((p.plus_iff _ _ _).mpr add).1 ho) add

theorem limits_one_end (t : Basis.Turning Q e f i) (l : Basis.SelectedLimits Q e f i) :
    OneEnd Q e i := panel_limits_one_end t.panel l

private theorem still_square (p : ReciprocalPanel Q e f i) :
    SquareNorm Q e x a ↔ NormGraph Q e f x a :=
  exists_congr fun _ => and_congr (p.star_iff _ _) (p.times_iff _ _ _)

theorem still_ball (m : Mobile Q e f i) (ho : Origin Q o) (ht : Positive Q e t) :
    Ball Q e o x t ↔ Bound Q e f x t := by
  have p := m.panel
  constructor
  · rintro (eq|⟨d,a,w,b,sub,na,nb,add⟩)
    · exact eq ▸ bound_zero m ho ht
    · have bd : Bound Q e f d t := ⟨a,b,(still_square p).mp na,⟨w,(still_square p).mp nb⟩,
        (p.plus_iff _ _ _).mp add⟩
      exact bound_opp m bd ⟨o,ho,p.moves.commute ho ((p.plus_iff _ _ _).mp sub)⟩
  · intro bx
    have rx : Radial Q e x := by
      obtain ⟨_,_,nx,_⟩ := id bx
      exact norm_input nx
    obtain ⟨d,xd⟩ := p.moves.solve ho rx (zero_axis ho)
    obtain ⟨a,b,na,⟨w,nb⟩,add⟩ := bound_opp m bx ⟨o,ho,xd⟩
    exact .inr ⟨d,a,w,b,(p.plus_iff _ _ _).mpr xd,(still_square p).mpr na,
      (still_square p).mpr nb,(p.plus_iff _ _ _).mpr add⟩

theorem still_end_iff (m : Mobile Q e f i) (ho : Origin Q o) :
    End Q e (Basis.Still Q e o) x ↔ Small Q e f x := by
  constructor
  · intro h t ht
    obtain ⟨j,mj,tail⟩ := h t ht
    exact (still_ball m ho ht).mp (tail j mj (still_later m.panel mj) o ⟨mj,rfl⟩)
  · intro small t ht
    exact ⟨o,.zero ho,fun _ _ _ _ g => g.2.symm ▸ (still_ball m ho ht).mpr (small t ht)⟩

theorem separated_of_still (m : Mobile Q e f i)
    (fixed : ∀ o, Origin Q o → ∀ x, End Q e (Basis.Still Q e o) x → x=o) : Separated Q e f := by
  intro x small
  obtain ⟨o,ho⟩ := m.tests.origin
  exact (fixed o ho x ((still_end_iff m ho).mpr small)).symm ▸ ho

theorem separated_iff_still (m : Mobile Q e f i) : Separated Q e f ↔
    ∀ o, Origin Q o → ∀ x, End Q e (Basis.Still Q e o) x → x=o :=
  ⟨fun sep _ ho _ h => m.panel.moves.zero_unique (sep _ ((still_end_iff m ho).mp h)) ho,
    separated_of_still m⟩

theorem still_of_one (t : Basis.Turning Q e f i) (one : OneEnd Q e i)
    (o : X) (ho : Origin Q o) (x : X) (h : End Q e (Basis.Still Q e o) x) : x=o := by
  have stay : End Q e (Basis.Still Q e o) o :=
    fun _ _ => ⟨o,.zero ho,fun _ _ _ _ s => .inl s.2⟩
  have run {z : X} (v : End Q e (Basis.Still Q e o) z) : Basis.Run Q e i (Basis.Still Q e o) z :=
    ⟨⟨t.still_printed ho,t.still_fast ho,v⟩,Basis.still_live Q e o⟩
  exact one _ _ _ (run h) (run stay)

theorem separated_of_one (m : Mobile Q e f i) (t : Basis.Turning Q e f i)
    (one : OneEnd Q e i) : Separated Q e f :=
  separated_of_still m (still_of_one t one)

#print axioms panel_limits_one_end
#print axioms limits_one_end
#print axioms still_ball
#print axioms still_end_iff
#print axioms separated_of_still
#print axioms separated_iff_still
#print axioms still_of_one
#print axioms separated_of_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
