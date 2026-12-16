import RelationalRound


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

local notation "L" => Links K

theorem rl_motion (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (m : Coupled K D) : Transport K D := by
  refine ⟨m.1,m.2.1,?_⟩
  intro x y u v xu yv z
  have a (i j : X) : Address K e i ↔ Address K e j :=
    ⟨fun _ => rl_address g (part j),fun _ => rl_address g (part i)⟩
  refine (g x y z).trans (Iff.trans ?_ (g u v z).symm)
  exact and_congr (a x u) (and_congr (a y v)
    (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr (m.entry xu yv) Iff.rfl))))

theorem rl_scan (s : Productive K e f o)
    (m : Transport K D) (xy : D x y) (ne : x≠y) :
    ∃ z, Origin L z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨_,F,_,scan,fin,_⟩,_⟩ := s
  exact (scan (fun G _ _ => G D ∨ ∃ z, Origin L z)
    (.inl m) (by
      rintro _ _ _ _ _ _ _ ⟨_,_,_,_,_,turn,_⟩ _
      obtain ⟨z,zero,_⟩ := turn.2.1
      exact .inr ⟨z,zero⟩)).resolve_left (fun h => (fin _ h _ _ xy).2 ne)

theorem rl_productive (g : Agree K (JointRead K e f o))
    (part : ∀ x, ob_occurs K x) : Productive K e f o := by
  obtain ⟨_,_,_,k⟩ := ob_active (part e)
  exact ⟨_,_,_,(g _ _ _).mp k⟩

/-- Only the scan, the raw read and repeated incidence tests
    are used to locate the exceptional name. -/
theorem rl_marks (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (m : Transport K D) (xy : D x y) (ne : x≠y) :
    Origin L o ∧ ¬ Origin L e ∧ AxisOrbit K e o := by
  have s := rl_productive g part
  have live : ¬ Origin L e := by
    intro he
    have every (x : X) : x=o ∨ Origin L x := by
      rcases rl_axis g part rep (.inr (fun ⟨t,h,_⟩ => he t h) : Radial L e x) with eq|⟨⟨_,_,a,ex⟩,_⟩
      · exact .inl eq
      exact .inr ((a.zero ex).mp he)
    obtain ⟨_,sl,me⟩ := s.slides
    have ho : Origin L o := by
      intro y oy
      have yo := (every y).resolve_right (fun hy => hy o (links_swap oy))
      have oo : L o o := yo ▸ oy
      apply he o
      apply (sl.along me o _).mp oo
      rcases every f with eq|hf
      · exact .inl eq
      exact .inr (fun ⟨t,h,_⟩ => hf t h)
    have all (x : X) : Origin L x :=
      (every x).elim (fun eq => eq.symm ▸ ho) id
    obtain ⟨_,_,_,_,_,_,_,_,_,stop,_⟩ := s
    exact stop_thin (rl_rows g) stop
      (fun t => ⟨fun h => (all x t h).elim,fun h => (all y t h).elim⟩) ne
  obtain ⟨z,hz⟩ := rl_scan s m xy ne
  have zo := (rl_axis g part rep (zero_axis hz)).resolve_right (fun p => p.1.live live hz)
  have ho : Origin L o := zo ▸ hz
  exact ⟨ho,live,rl_axes g part rep ho live⟩

theorem rl_trial (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (sweep : RawOrient K e) (swap : RawSwap K e f) (ne : e≠f) :
    Trial K e f o ∧ ¬ Origin L e := by
  obtain ⟨D,c,ef,fe⟩ := swap
  have m := rl_motion g part c
  obtain ⟨ho,active,axis⟩ := rl_marks g part rep m ef ne
  have orient : Orient K e := by
    intro x
    obtain ⟨y,U,j,xy,a⟩ := sweep x
    exact ⟨y,⟨U,rl_motion g part j,xy⟩,a⟩
  have row := (rl_productive g part).constant_any ho orient (fun x y z => (g x y z).mpr)
  exact ⟨⟨row,ho,axis,orient,D,m,ef,fe,fun _ _ _ _ _ => c.stable⟩,active⟩

#print axioms rl_motion
#print axioms rl_scan
#print axioms rl_productive
#print axioms rl_marks
#print axioms rl_trial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
