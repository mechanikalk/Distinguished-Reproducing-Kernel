import ObservedCarrier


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

/-- A constant answer is admissible if every occupied cell allows
    it, even when that cell allows other outputs too. -/
def ob_flat (K : X → X → X → Prop) (a : X) :=
  ∀ x y z, K x y z → K x y a

/-- In a scan with no consumed step the original transports already
    satisfy the stopping criterion. Every cell can then stop immediately. -/
theorem ob_still (g : OrbitEquation K e f o) (pop : Seed.Populated K) :
    ob_flat K e ∨ ∃ z, Origin L z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨_,F,_,scan,fin,_⟩,_⟩ := g.productive.mp pop
  have cases := scan (fun G _ _ => G=Transport K ∨ ∃ z, Origin L z)
    (.inl rfl) (by
      rintro _ _ _ _ _ _ _ ⟨_,_,_,_,_,turn,_⟩ _
      obtain ⟨z,zero,_⟩ := turn.2.1
      exact .inr ⟨z,zero⟩)
  rcases cases with eq|found
  · subst F
    have stop : JointStop K e f o e :=
      ⟨e,Transport K,o,fun _ init _ => init,fin,fun _ => Iff.rfl⟩
    left
    intro x y z cell
    obtain ⟨ax,ay,h,_,b,tick,_,entry,_⟩ := (g.read _ _ _).mp cell
    exact (g.read _ _ _).mpr ⟨ax,ay,h,e,b,tick,stop,entry,fun _ init _ => init⟩
  exact .inr found

/-- A silent first mark would make every row silent. The unit
    track then works on every occupied cell, with the same clock. -/
theorem ob_blank (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (blank : Origin L e) : ob_flat K e := by
  have all (x : X) : Origin L x := by
    intro y h
    exact se_active g ax ⟨x,e,fun eq => blank y (eq ▸ h)⟩ blank
  intro x y z h
  obtain ⟨a,b,_,t,_,tick,stop,_,path⟩ := (g.read _ _ _).mp h
  obtain ⟨_,M,_,sl,oe,_⟩ := id tick
  apply (g.read x y e).mpr
  refine ⟨a,b,_,t,e,tick,stop,⟨o,M,⟨zero_axis (all o),?_⟩,sl,oe,oe⟩,
    joint_track_unit (all o) (sl.along oe) path⟩
  exact fun _ _ _ _ _ _ _ => ⟨fun l => (all x _ l).elim,fun l => (all o _ l).elim⟩

theorem ob_unfreeze (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (pop : Seed.Populated K) (sep : ¬ ob_flat K e) :
    Origin L o ∧ ¬ Origin L e ∧ e≠o := by
  have ne : ¬ Origin L e := fun h => sep (ob_blank g ax h)
  obtain ⟨z,hz⟩ := (ob_still g pop).resolve_left sep
  have zo := (pp_cover ax z ⟨z,zero_axis hz,fun _ => Iff.rfl⟩).resolve_right
    (fun p => p.live ne hz)
  have ho : Origin L o := zo ▸ hz
  exact ⟨ho,ne,fun eq => ne (eq.symm ▸ ho)⟩

/-- In a returned frame constant readout is excluded constructively.
    The origin row and the unit diagonal already suffice. -/
theorem ob_contrast (r : ReturnsAt K e f o) : ¬ ∃ a, ob_flat K a := by
  rintro ⟨a,flat⟩
  have first := r.1.1 o
  have eq := datum_functional r.datum _ _ _ _ (flat _ _ _ first) first
  subst a
  obtain ⟨_,h⟩ := Escape.table_value r e e
  exact ob_missed r (flat _ _ _ h)

#print axioms ob_flat
#print axioms ob_still
#print axioms ob_blank
#print axioms ob_unfreeze
#print axioms ob_contrast
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
