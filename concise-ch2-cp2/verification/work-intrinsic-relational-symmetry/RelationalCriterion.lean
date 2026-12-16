import RelationalRow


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

/-- One absent entry rules out both the silent relation and
    termination of the scan at its initial step. -/
theorem rl_at_origin (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rad : ∀ {a}, Radial L e a → a=o ∨ Partner K e a) (miss : ¬ K e e e) : Origin L o ∧ ¬ Origin L e := by
  obtain ⟨x,y,z,a,b,h,t,w,tick,stop,_,path⟩ := rl_productive g part
  have live : ¬ Origin L e := by
    intro he
    have all (v : X) : Origin L v := by
      intro c link
      obtain ⟨i,ei⟩ := rl_axis_hit g link
      exact he i ei
    have row (v : X) : SameRow L v e :=
      fun i => ⟨fun l => (all v i l).elim,fun l => (he i l).elim⟩
    obtain ⟨_,M,_,sl,oe,_⟩ := id tick
    apply miss
    apply ((rl_rows g).2.2 (row x) (row y) e).mp
    apply (g x y e).mpr
    refine ⟨a,b,h,t,e,tick,stop,⟨o,M,⟨zero_axis (all o),?_⟩,sl,oe,oe⟩,
      joint_track_unit (all o) (sl.along oe) path⟩
    exact fun _ _ _ _ _ _ _ => ⟨fun l => (all x _ l).elim,fun l => (all o _ l).elim⟩
  refine ⟨?_,live⟩
  obtain ⟨_,F,_,scan,fin,_⟩ := stop
  have cases := scan (fun G _ _ => G=Transport K ∨ ∃ z, Origin L z)
    (.inl rfl) (by
      rintro _ _ _ _ _ _ _ ⟨_,_,_,_,_,turn,_⟩ _
      obtain ⟨c,zero,_⟩ := turn.2.1
      exact .inr ⟨c,zero⟩)
  rcases cases with eq|⟨c,hc⟩
  · subst F
    have base : JointStop K e f o e :=
      ⟨e,Transport K,o,fun _ init _ => init,fin,fun _ => Iff.rfl⟩
    have ea := rl_address g (part e)
    exact (miss ((g e e e).mpr ⟨ea,ea,h,e,h,tick,base,tick,fun _ init _ => init⟩)).elim
  have co := (rad (zero_axis hc)).resolve_right (fun p => p.live live hc)
  exact co ▸ hc

theorem rl_missed (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (miss : ¬ K e e e) : Origin L o ∧ ¬ Origin L e :=
  rl_at_origin g part (fun h => (rl_axis g part rep h).imp id And.left) miss

/-- The two extra geometric tests read just the binary relation. -/
def rl_rule (Q : X → X → Prop) (e f o : X) := rl_round Q e o ∧ rl_patch Q e f

/-- Neither the closure under substitutions nor an actual motion
    or its orientation is specified in this test. -/
def rl_input (K : X → X → X → Prop) :=
  ∃ e f o, Agree K (JointRead K e f o) ∧ ¬ K e e e ∧ rl_rule (Links K) e f o

theorem rl_selected (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (rule : rl_rule L e f o) :
    OrbitEquation K e f o ∧ lg_repeat K e o ∧ ∃ i, Partner K f i ∧ pp_input K e i o := by
  obtain ⟨ho,live⟩ := rl_missed g part rule.1 miss
  have ax := rl_axes g part rule.1 ho live
  exact rl_recover g part rule.1 (rl_global g part ho live ax rule.2)
    (rl_pivot g part ho ax rule.2) ho live

theorem rl_iff : cl_datum K ↔ (∀ x, ob_occurs K x) ∧ rl_input K := by
  constructor
  · intro d
    obtain ⟨e,f,o,h⟩ := cl_unmarked.mp d
    obtain ⟨r,hist⟩ := pp_exact.mp h
    exact ⟨ob_all r,e,f,o,r.read,ob_missed r,rl_round_of r ((lg_history r).mpr hist),rl_patch_of r⟩
  rintro ⟨part,e,f,o,g,miss,rule⟩
  obtain ⟨_,_,i,_,h⟩ := rl_selected g part miss rule
  exact cl_unmarked.mpr ⟨e,i,o,h⟩

theorem rl_only (K : X → X → X → Prop) :
    cl_datum (ob_table K) ↔ rl_input (ob_table K) :=
  rl_iff.trans ⟨fun d => d.2,fun h => ⟨ob_support K,h⟩⟩

#print axioms rl_at_origin
#print axioms rl_missed
#print axioms rl_rule
#print axioms rl_input
#print axioms rl_selected
#print axioms rl_iff
#print axioms rl_only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
