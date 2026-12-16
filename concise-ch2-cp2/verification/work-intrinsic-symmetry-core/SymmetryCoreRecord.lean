import SymmetryCoreOperators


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

/-- Re-elaborate the law on the relation extracted from the very
    table it reconstructs. Agreement is entry by entry. -/
theorem sc_table :
    cl_datum K ↔ ∃ e o, sc_base (Links K) e o ∧ sc_cycle (Links K) e o ∧
      Agree K (Dual (Links K) e true) := by
  constructor
  · intro d
    obtain ⟨e,f,o,inpt⟩ := cl_unmarked.mp d
    obtain ⟨r,hist⟩ := pp_exact.mp inpt
    have u : RealizesTable (Links K) e f o K := ⟨r.datum,r.expand.edges⟩
    have st := (start_realizes.mp u).1
    exact ⟨e,o,sc_base_of st,sc_cycle_of st ((rl_history r).mpr hist),u.dual⟩
  rintro ⟨e,o,g,c,eq⟩
  obtain ⟨f,st,rep⟩ := sc_recover.mp ⟨g,c⟩
  have r := (sx_dual st).1
  obtain ⟨d,val⟩ := dual_tests_datum.mp r.datum
  have edge := eq.edges.reverse
  have k : Datum K e f o := dual_tests_datum.mpr
    ⟨move_tests d edge,fun x y z => (eq x y z).trans ((val x y z).trans (edge.dual e true x y z))⟩
  exact (br_all (datum_returns_at k) (fun _ _ => Iff.rfl)).mp
    (sx_binary.mp (sc_previous.mp ⟨e,o,g,c⟩))

/-- At every depth a returned table records its own relational
    conditions and the rules that read them back. -/
theorem sc_record (n : Nat) :
    cl_datum K ↔ ∃ e o,
      let Q := Links K
      let R := fold_record K n
      R (sc_base Q e o) ∧ R (sc_cycle Q e o) ∧ R (Agree K (Dual Q e true)) ∧
      R (sc_base Q e o ∧ sc_cycle Q e o ↔ ∃ f, Start Q e f o ∧ rl_round Q e o) ∧
      R (sc_datum Q) ∧ R (cl_datum K) ∧
      R (cl_datum K ↔ ∃ a b, sc_base Q a b ∧ sc_cycle Q a b ∧ Agree K (Dual Q a true)) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P) := by
  constructor
  · intro d
    obtain ⟨e,o,g,c,eq⟩ := sc_table.mp d
    obtain ⟨_,_,_,inpt⟩ := cl_unmarked.mp d
    have r := (pp_exact.mp inpt).1
    have put := fold_write r n
    exact ⟨e,o,put _ g,put _ c,put _ eq,put _ sc_recover,put _ ⟨e,o,g,c⟩,put _ d,
      put _ sc_table,(fold_rules r n).1⟩
  rintro ⟨e,o,g,c,eq,_⟩
  exact sc_table.mpr ⟨e,o,fold_read n _ g,fold_read n _ c,fold_read n _ eq⟩

#print axioms sc_table
#print axioms sc_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
