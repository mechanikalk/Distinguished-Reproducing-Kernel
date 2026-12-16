import SignedRawTests
import SignedNameReport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Decide the older whole-comparison requirement at any constant
    output of either face. The two literal tests already follow from
    the face, while this condition also tests the use of names. -/
theorem hs_raw_whole (face : hs_face K) (unit : hs_unit K e) :
    WholeComparison K ↔
      ¬ Links K e e ∧ Thin (Links K) ∧ DistinctAxis (Links K) e := by
  constructor
  · intro whole
    obtain ⟨pop,fixed⟩ := hs_rebuild_fixed.mp face
    obtain ⟨_,thin,i,ui,off,dist⟩ := hs_name_input.mp ⟨whole,(hs_raw_fixed pop fixed).1⟩
    have row : SameRow (Links K) e i := by
      rcases hs_face_at face unit with ⟨_,s⟩|⟨_,s⟩
      · exact (hs_common_unit s).1.mp ui
      exact (hs_common_unit s).2.mp ui
    have eq : e=i := dist (.inl rfl) row
    subst i
    exact ⟨off,thin,dist⟩
  rintro ⟨off,thin,dist⟩
  rcases hs_face_at face unit with ⟨_,s⟩|⟨on,_⟩
  · exact (hs_name_point s thin dist).1
  exact (off on).elim

theorem hs_raw_selection (s : rax_solution Q e K L) :
    (WholeComparison K ↔ Thin (Links K) ∧ DistinctAxis (Links K) e) ∧
    ¬ WholeComparison L := by
  obtain ⟨first,second⟩ := hs_face_of s
  obtain ⟨off,on⟩ := hs_face_order s
  have a := hs_raw_whole first (e := e) ((hs_common_unit s).1.mpr am_refl)
  have b := hs_raw_whole second (e := e) ((hs_common_unit s).2.mpr am_refl)
  exact ⟨⟨fun h => (a.mp h).2,fun h => a.mpr ⟨off,h⟩⟩,fun h => (b.mp h).1 on⟩

/-- The recorded geometry can use the literal dual on the original
    names. Neither whole comparison nor the two closing tests occur
    in the recorded premise. -/
theorem hs_raw_record :
    ((∃ x y z, K x y z) ∧ (∀ x y z, hs_rebuild K x y z ↔ K x y z)) ↔
      ∃ e o f, pure_record K (pure_record (hs_dual K)
        (hs_geometry (Links K) e o f K (hs_dual K) ∨
          hs_geometry (Links K) e o f (hs_dual K) K)) := by
  constructor
  · intro input
    obtain ⟨e,s|s⟩ := hs_face_runs.mp (hs_rebuild_fixed.mpr input)
    · have t : rax_solution (Links K) e K (hs_dual K) :=
        hs_replace_tables s (fun _ _ _ => Iff.rfl) (hs_group_duality s).1
      obtain ⟨o,f,g⟩ := hs_report t
      exact ⟨e,o,f,(au_both (rax_solution_iff.mp t)).mpr (.inl g)⟩
    have t : rax_solution (Links K) e (hs_dual K) K :=
      hs_replace_tables s (hs_group_duality s).2 (fun _ _ _ => Iff.rfl)
    obtain ⟨o,f,g⟩ := hs_report t
    obtain ⟨a,b⟩ := au_ready (rax_solution_iff.mp t)
    exact ⟨e,o,f,pure_record_write b (pure_record_write a (.inr g))⟩
  rintro ⟨e,o,f,r⟩
  apply hs_rebuild_fixed.mp
  rcases pure_record_read (pure_record_read r) with g|g
  · exact (hs_face_of g.2.1).1
  exact (hs_face_of g.2.1).2

/-- Recover the two tests on both faces and the action on all entries
    without changing the carrier. In either orientation the two tables
    can be computed from one another. -/
theorem hs_raw_readback (pop : ∃ x y z, K x y z)
    (fixed : ∀ x y z, hs_rebuild K x y z ↔ K x y z) :
    hs_point_return K ∧ hs_path_return K ∧
    hs_point_return (hs_dual K) ∧ hs_path_return (hs_dual K) ∧
    (∀ x y z, hs_dual (hs_dual K) x y z ↔ K x y z) ∧
    (∀ R, Transport K R ↔ Transport (hs_dual K) R) ∧
    ¬ (WholeComparison K ∧ WholeComparison (hs_dual K)) := by
  obtain ⟨e,o,f,r⟩ := hs_raw_record.mp ⟨pop,fixed⟩
  rcases pure_record_read (pure_record_read r) with g|g
  · have s := g.2.1
    obtain ⟨⟨a,b⟩,c,d⟩ := hs_raw_tests s
    exact ⟨a,b,c,d,(hs_group_duality s).2,fun _ => hs_raw_transport s,
      fun h => (hs_raw_selection s).2 h.2⟩
  have s := g.2.1
  obtain ⟨⟨c,d⟩,a,b⟩ := hs_raw_tests s
  exact ⟨a,b,c,d,(hs_group_duality s).1,fun _ => (hs_raw_transport s).symm,
    fun h => (hs_raw_selection s).2 h.1⟩

/-- Even with unique compact outputs and distinct names on its
    scalar line, both literal tests can hold on both faces while the
    old whole comparison fails on both. The geometry is still recorded. -/
theorem hs_raw_duplicate :
    ∃ (Y : Type) (U V : Y → Y → Y → Prop) (i j k : Y),
      pure_record U (pure_record V (hs_geometry (Links U) i j k U V)) ∧
      (∀ x y z t, U x y z → U x y t → z=t) ∧ DistinctAxis (Links U) i ∧
      hs_point_return U ∧ hs_path_return U ∧ hs_point_return V ∧ hs_path_return V ∧
      ¬ WholeComparison U ∧ ¬ WholeComparison V := by
  obtain ⟨Y,U,V,i,s,axis,one,_,_,no⟩ := hs_name_obstruction
  obtain ⟨j,k,_,record,_⟩ := hs_recorded s
  obtain ⟨⟨a,b⟩,c,d⟩ := hs_raw_tests s
  exact ⟨Y,U,V,i,j,k,record,one,axis,a,b,c,d,no,(hs_raw_selection s).2⟩

#print axioms hs_raw_whole
#print axioms hs_raw_selection
#print axioms hs_raw_record
#print axioms hs_raw_readback
#print axioms hs_raw_duplicate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
