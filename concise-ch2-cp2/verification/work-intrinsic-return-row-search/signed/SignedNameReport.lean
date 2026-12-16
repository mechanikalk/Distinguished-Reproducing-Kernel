import SignedNameAlias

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

/-- Exact criterion for a presentation of the pair by one returning
    table and its computed dual. No conditions on raw equality of
    input names occur on the left. -/
theorem hs_name_presentation :
    ((∃ e, rax_solution (Links K) e K L) ∧ rw_indexed (Links K)) ↔
      ∃ (Y : Type) (U : Y → Y → Y → Prop) (F : X → Y → Prop),
        Bridge (Links K) (Links U) F ∧ (∀ a b, SameRow (Links U) a b → a=b) ∧
        ir_carry F K U ∧ ir_carry F L (hs_dual U) ∧
        WholeComparison U ∧ hs_point_return U := by
  constructor
  · rintro ⟨⟨e,s⟩,idx⟩
    obtain ⟨Y,U,F,_,d,_,sep,k,l,_,h⟩ := hs_name_separate s idx
    exact ⟨Y,U,F,d,sep,k,l,h⟩
  rintro ⟨Y,U,F,d,_,k,l,whole,test⟩
  exact hs_name_reflect d.left d.right k l whole test

/-- A single fixed input table suffices, provided its compact unit
    column is single-valued on scalars. The constructed presentation
    records the geometry with neither marked return nor point test
    among the recorded premises. -/
theorem hs_name_from_column
    (fixed : ∀ x y z, hs_rebuild K x y z ↔ K x y z)
    (u : hs_unit K e) (off : ¬ Links K e e)
    (one : ∀ a, Aligned (Links K) e a → ∀ z t, K a e z → K a e t → z=t) :
    ∃ (Y : Type) (U : Y → Y → Y → Prop) (F : X → Y → Prop) (E : Y),
      Bridge (Links K) (Links U) F ∧ F e E ∧
      (∀ a b, SameRow (Links U) a b → a=b) ∧
      ir_carry F K U ∧ ir_carry F (hs_dual K) (hs_dual U) ∧
      WholeComparison U ∧ hs_point_return U ∧
      ∃ o g, pure_record U (pure_record (hs_dual U)
        (hs_geometry (Links U) E o g U (hs_dual U))) := by
  obtain ⟨j,row⟩ := u
  have face : hs_face K := hs_rebuild_fixed.mpr ⟨⟨j,e,e,row e⟩,fixed⟩
  rcases hs_face_at face ⟨j,row⟩ with ⟨_,s⟩|⟨on,_⟩
  · have pair : rax_solution (Links K) e K (hs_dual K) :=
      hs_replace_tables s (fun _ _ _ => Iff.rfl) (hs_group_duality s).1
    obtain ⟨Y,U,F,E,d,de,sep,k,l,⟨f,o,r⟩,whole,test⟩ :=
      hs_name_separate pair (hs_name_index pair one)
    obtain ⟨g,record⟩ := (hs_path_record r).mp ((hs_point_paths r).mp test)
    exact ⟨Y,U,F,E,d,de,sep,k,l,whole,test,o,g,record⟩
  exact (off on).elim

#print axioms hs_name_presentation
#print axioms hs_name_from_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
