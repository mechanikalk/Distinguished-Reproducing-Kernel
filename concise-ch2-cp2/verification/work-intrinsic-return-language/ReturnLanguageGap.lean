import ReturnLanguageLaw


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

/-- All full replies reproduce the same table. Old entries survive
    and new diagonal labels appear. Even together with partner
    tables and the two product identities, this can miss the sentence
    for every possible pair of marks. -/
theorem ptl_gap :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ WholeComparison K ∧
      (∀ A, FullReply K A → Agree K A ∧ Expands K A) ∧
      Expands K K ∧ History.Continues K e f o ∧
      (∃ d, ordered_products r.spine d) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      ¬ ptl_cells K ∧ ¬ ir_table K ∧ ¬ ir_datum (Links K) ∧ ¬ ptl_sentence (Links K) := by
  obtain ⟨X,K,L,e,f,o,r,du,grow,history,prod,_,miss,_,_,_,bad,_⟩ := mi_gap
  have w := datum_full r.datum
  have no : ¬ ptl_sentence (Links K) := fun h => bad ((ptl_comparison w).mp h)
  exact ⟨X,K,L,e,f,o,r,du,w,fun _ a => ⟨w.same a,history.1 _ a⟩,grow,history,prod,miss,
    fun t => no ((ptl_loop w).mpr t),fun t => bad (ir_table_iff.mpr ⟨r.thin,t⟩),
    fun t => no (ptl_datum.mpr t),no⟩

#print axioms ptl_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
