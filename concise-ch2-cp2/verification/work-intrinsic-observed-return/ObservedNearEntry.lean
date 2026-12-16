import ObservedNearSingle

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


variable {S T : X → Prop}

local notation "L" => Links K
variable {U V : X → X → Prop}


/-- One observed contact follows from nontriviality and sight.
    No requirement that a particular row has an occupied cell. -/
theorem on_contact (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (many : ∃ a b : X, a≠b) (view : on_sight K e f) :
    ∃ x, Links K e x := by
  obtain ⟨x,_,ex⟩ := (view e).resolve_left (se_active g ax many)
  exact ⟨x,ex⟩

/-- The shared input supplies a proper edge and a normalized mark.
    The latter can differ from the one in the equation. -/
theorem on_start (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (many : ∃ a b : X, a≠b) (ho : Origin L o)
    (view : on_sight K e f) (test : on_mixed K e f) :
    (∃ x, Links K e x ∧ e≠x) ∧ lg_near K e ∧ ∃ i, Partner K f i ∧ ReturnsAt K e i o := by
  obtain ⟨x,ex⟩ := on_contact g ax many view
  have near := on_near g ho (pp_cover ax) view test
  obtain ⟨i,p,r⟩ := se_return g ax near many ex
  refine ⟨⟨x,ex,?_⟩,near,i,p,r⟩
  intro eq
  subst x
  exact (Temperature.diagonal r ((compact_link r).mpr ex)).2.2 ho

theorem on_repeat (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (many : ∃ a b : X, a≠b) (ho : Origin L o)
    (view : on_sight K e f) (test : on_mixed K e f) :
    (∃ x, Links K e x ∧ e≠x) ∧ lg_near K e ∧ ∃ i, Partner K f i ∧ pp_input K e i o := by
  obtain ⟨hit,near,i,p,r⟩ := on_start g (se_axis g rep) many ho view test
  exact ⟨hit,near,i,p,pp_exact.mpr ⟨r,(lg_history r).mp rep⟩⟩

/-- The silent point need not be identified with o in advance.
    Coverage and activity force that identification. -/
theorem on_datum : cl_datum K ↔
    (∃ a b : X, a≠b) ∧ (∃ z, Origin L z) ∧
      ∃ e f o, OrbitEquation K e f o ∧ lg_repeat K e o ∧
        on_sight K e f ∧ on_mixed K e f := by
  constructor
  · intro d
    obtain ⟨e,f,o,x,g,rep,ho,ex,view,test⟩ := on_exact.mp d
    exact ⟨⟨e,o,fun eq => ho x (eq ▸ ex)⟩,⟨o,ho⟩,e,f,o,g,rep,view,test⟩
  rintro ⟨many,⟨z,hz⟩,e,f,o,g,rep,view,test⟩
  have ne := se_active g (se_axis g rep) many
  have zo := (lg_cover rep z ⟨z,zero_axis hz,fun _ => Iff.rfl⟩).resolve_right
    (fun p => p.live ne hz)
  obtain ⟨_,_,i,_,d⟩ := on_repeat g rep many (zo ▸ hz) view test
  exact cl_unmarked.mpr ⟨e,i,o,d⟩

#print axioms on_contact
#print axioms on_start
#print axioms on_repeat
#print axioms on_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
