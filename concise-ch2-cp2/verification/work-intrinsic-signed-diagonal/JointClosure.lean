import ScriptSignEntry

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
open NativeIncidencePlane (Power)


open Positive ReversalAxis

open ScriptSign

/-- The earlier closure and compact return already supply every script
    needed for the history condition. -/
theorem joint_closure_history (closed : Flow.ClosedTable K) (whole : WholeComparison K) :
    script_sign_history K := by
  obtain ⟨_,_,_,p⟩ := (Common.original K).mpr ⟨closed,whole⟩
  exact (script_sign_entry (Repeat.forget p)).2.1

/-- Among closed tables absence of a pole is the exact condition for
    a marked return together with the new growth and recordings. -/
theorem joint_closure_compact (closed : Flow.ClosedTable K) :
    ¬ Pole K ↔ ∃ e f o, ReturnsAt K e f o ∧ script_sign_history K ∧
      (∀ x, ¬ Origin (Links K) x → script_sign_growth K x) ∧
      UnitCoverage (Links K) ∧ ordered_cycle K ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      VerifiedBit K (script_sign_history K) ∧
      Range.Early K (∀ x, Radial (Links K) e x → ∃ y, Times (Links K) e f y y x) := by
  constructor
  · intro clear
    have whole := (closed_whole_iff closed).mpr clear
    obtain ⟨e,f,o,p⟩ := (Common.original K).mpr ⟨closed,whole⟩
    exact ⟨e,f,o,((Common.criterion K).mp p).1,(script_sign_entry (Repeat.forget p)).2⟩
  rintro ⟨_,_,_,r,_⟩
  exact whole_no_pole (datum_full r.datum)

/-- Either closed sign recovers a compact companion on the same carrier.
    The sign with marked return and growing linked transformations is unique.
    The original input can itself be the reciprocal sign. -/
theorem joint_closure_dual (closed : Flow.ClosedTable K) :
    ∃ e f i, let Q := TableEdges K
      Basis.Full Q e f i ∧ (∃ s, Agree K (Dual Q e s)) ∧
      ∀ s, let L := Dual Q e s
        Flow.ClosedTable L ∧
        ((WholeComparison L ∧ script_sign_history L) ↔ s=true) := by
  obtain ⟨e,f,i,full,both,agree⟩ := closed_pair closed
  refine ⟨e,f,i,full,agree,?_⟩
  intro s L
  obtain ⟨cl,iff⟩ := both s
  refine ⟨cl,fun h => iff.mp h.1,fun eq => ?_⟩
  exact ⟨iff.mpr eq,joint_closure_history cl (iff.mpr eq)⟩

#print axioms joint_closure_history
#print axioms joint_closure_compact
#print axioms joint_closure_dual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
