import SignedPathReport
import ReturnCubicGapTransfer
import ReturnMacFirst
import ReturnMacSecond

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Recover the earlier signed solution on either of the two contact
    relations, using the second table computed by the literal formula. -/
theorem hs_path_faces (r : ReturnsAt K e f o) (test : hs_path_return K)
    (side : Q=Links K ∨ Q=Links (hs_dual K)) :
    rf_solution Q e K (hs_dual K) := by
  have closed := (hs_path_axis r).mp test
  have law := (hs_start_law (dual_tests_start.mp (links_tests r.datum))).mp closed
  have base := (sgl_equation.mp (tn_direct law)).1
  have other := (hs_group_duality (hs_heat_faces r closed)).1
  have sol : rf_solution (Links K) e K (hs_dual K) :=
    sgl_equation.mpr ⟨base,(Release.geometry r).2.2.2,other⟩
  rcases side with left|right
  · exact left.symm ▸ sol
  exact right.symm ▸ (rf_again sol).2.1

/-- The row arithmetic can express the question whether the doubled
    unit has a cube root. The answer is visible in the compact table. -/
theorem hs_path_cube (r : ReturnsAt K e f o) (test : hs_path_return K) :
    tx_root (Links K) e o ↔ cb_target K e := by
  obtain ⟨_,_,_,_,_,eq⟩ := tx_present r
    (hs_path_faces (Q := Links K) r test (.inl rfl))
  exact eq.symm

/-- A bridge between any two faces preserves that answer, even if
    it was given without marked points or a map of scalar operations. -/
theorem hs_path_cube_invariant {Y : Type} {U : Y → Y → Y → Prop}
    {i j k : Y} {R : Y → Y → Prop} {G : X → Y → Prop}
    (r : ReturnsAt K e f o) (s : ReturnsAt U i j k)
    (h : hs_path_return K) (t : hs_path_return U)
    (left : Q=Links K ∨ Q=Links (hs_dual K))
    (right : R=Links U ∨ R=Links (hs_dual U)) (edge : Bridge Q R G) :
    tx_root (Links K) e o ↔ tx_root (Links U) i k := by
  have a := hs_path_faces r h left
  have b := hs_path_faces s t right
  have eq := cb_target_iff a b ⟨G,(tn_incidence a b).mpr (.inl edge)⟩
  exact (hs_path_cube r h).trans (eq.trans (hs_path_cube s t).symm)

/-- Two closed examples of the same unmarked test. Both record their
    geometry. No choice of face on either side identifies the carriers
    by a total, onto contact correspondence. -/
theorem hs_path_models :
    ∃ (X Y : Type) (K : X → X → X → Prop) (U : Y → Y → Y → Prop)
      (e f o g : X) (i j k l : Y),
      (WholeComparison K ∧ hs_path_return K) ∧
      (WholeComparison U ∧ hs_path_return U) ∧
      ReturnsAt K e f o ∧ ReturnsAt U i j k ∧
      pure_record K (pure_record (hs_dual K) (hs_geometry (Links K) e o g K (hs_dual K))) ∧
      pure_record U (pure_record (hs_dual U) (hs_geometry (Links U) i k l U (hs_dual U))) ∧
      ¬ tx_root (Links K) e o ∧ tx_root (Links U) i k ∧
      ∀ Q R, (Q=Links K ∨ Q=Links (hs_dual K)) → (R=Links U ∨ R=Links (hs_dual U)) →
        ¬ ∃ G, Bridge Q R G := by
  obtain ⟨X,K,_,e,f,o,_,a,miss,_⟩ := mc_first
  obtain ⟨Y,U,_,i,j,k,_,b,hit,_⟩ := mc_second
  have r := a.1
  have s := b.1
  have h := (hs_path_axis r).mpr ((hs_start_law a.2.2.1).mpr a.2.1)
  have t := (hs_path_axis s).mpr ((hs_start_law b.2.2.1).mpr b.2.1)
  obtain ⟨g,old⟩ := (hs_path_record r).mp h
  obtain ⟨l,new⟩ := (hs_path_record s).mp t
  have no : ¬ tx_root (Links K) e o := fun root => miss ((hs_path_cube r h).mp root)
  have yes := (hs_path_cube s t).mpr hit
  refine ⟨X,Y,K,U,e,f,o,g,i,j,k,l,⟨datum_full r.datum,h⟩,⟨datum_full s.datum,t⟩,
    r,s,old,new,no,yes,?_⟩
  rintro Q R left right ⟨G,edge⟩
  exact no ((hs_path_cube_invariant r s h t left right edge).mpr yes)

#print axioms hs_path_faces
#print axioms hs_path_cube
#print axioms hs_path_cube_invariant
#print axioms hs_path_models
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
