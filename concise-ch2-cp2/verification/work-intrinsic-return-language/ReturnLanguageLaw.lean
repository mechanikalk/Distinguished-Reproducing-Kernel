import ReturnLanguageDatum
import ReturnLanguageTable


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

theorem ptl_comparison (w : WholeComparison K) :
    ptl_sentence (Links K) ↔ cl_datum K := by
  obtain ⟨e,f,o,r⟩ := comparison_one.mp w
  have thin : Thin (Links K) := r.thin
  have link : Equivalent (Links K) (Links K) := fun _ _ => Iff.rfl
  exact ptl_datum.trans ((show ir_datum (Links K) ↔ Thin (Links K) ∧ ir_datum (Links K)
    from ⟨fun h => ⟨thin,h⟩,And.right⟩).trans (ir_old.symm.trans
      (sc_previous.trans (sx_binary.trans (br_all r link)))))

theorem ptl_cell_iff (r : ReturnsAt K e f o) : ptl_cells K ↔ pp_cells K e := by
  constructor
  · rintro ⟨z,a,row,c⟩
    have eq := datum_functional r.datum _ _ _ _ (row o) (positive_column r z)
    exact eq ▸ c
  exact fun c => ⟨o,e,r.1.1,c⟩

theorem ptl_loop (w : WholeComparison K) : ptl_sentence (Links K) ↔ ptl_cells K := by
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  refine (ptl_comparison w).trans (cl_exact.trans ?_)
  have law := (cl_iff r).trans ((pp_iff r).symm.trans (ptl_cell_iff r).symm)
  exact ⟨fun h => law.mp h.2,fun h => ⟨w,law.mpr h⟩⟩

theorem ptl_growth (w : WholeComparison K) :
    ptl_cells K ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T := by
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  exact (ptl_cell_iff r).trans ((pp_iff r).trans ((cl_iff r).symm.trans (cl_finite_iff r)))

/-- Exact characterization on tables with no provably distinct duplicate names. -/
theorem ptl_return : Thin (Links K) ∧ ir_table K ↔ WholeComparison K ∧ ptl_cells K := by
  apply ir_table_iff.symm.trans
  exact ⟨fun h => ⟨h.1,(ptl_loop h.1).mp ((ptl_comparison h.1).mpr h)⟩,
    fun ⟨w,c⟩ => (ptl_comparison w).mp ((ptl_loop w).mpr c)⟩

#print axioms ptl_comparison
#print axioms ptl_cell_iff
#print axioms ptl_loop
#print axioms ptl_growth
#print axioms ptl_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
