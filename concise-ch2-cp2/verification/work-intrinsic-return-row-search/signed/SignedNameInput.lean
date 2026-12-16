import SignedNameReturn
import SignedPointReport
import SignedRebuild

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

theorem hs_name_point (s : rax_solution (Links K) e K L)
    (thin : Thin (Links K)) (dist : DistinctAxis (Links K) e) :
    WholeComparison K ∧ hs_point_return K := by
  obtain ⟨f,o,r⟩ := hs_name_back s thin dist
  have pair : rax_solution (Links K) e K (hs_dual K) :=
    hs_replace_tables s (fun _ _ _ => Iff.rfl) (hs_group_duality s).1
  exact ⟨datum_full r.datum,(hs_point_paths r).mpr ((hs_path_pair r).mpr pair)⟩

/-- The fixed table is oriented by its own constant row. The two
    conditions on names can be read entirely on its link relation. -/
theorem hs_name_input :
    (WholeComparison K ∧ hs_point_return K) ↔
      (∀ x y z, hs_rebuild K x y z ↔ K x y z) ∧ Thin (Links K) ∧
        ∃ e, hs_unit K e ∧ ¬ Links K e e ∧ DistinctAxis (Links K) e := by
  constructor
  · rintro ⟨whole,test⟩
    obtain ⟨e,f,o,r⟩ := comparison_one.mp whole
    have s := (hs_path_pair r).mp ((hs_point_paths r).mp test)
    obtain ⟨face,u,off,_⟩ := hs_from_compact.mp s
    obtain ⟨thin,dist⟩ := (hs_name_at s).mp ⟨f,o,r⟩
    exact ⟨(hs_rebuild_fixed.mp face).2,thin,e,u,off,dist⟩
  rintro ⟨fixed,thin,e,u,off,dist⟩
  obtain ⟨j,row⟩ := u
  have face : hs_face K := hs_rebuild_fixed.mpr ⟨⟨j,e,e,row e⟩,fixed⟩
  rcases hs_face_at face ⟨j,row⟩ with ⟨_,s⟩|⟨on,_⟩
  · exact hs_name_point s thin dist
  exact (off on).elim

/-- Replace the entire original marked return in the record by the
    exact requirements on names. The reverse implication reconstructs
    the return witness after reading the record. -/
theorem hs_name_record :
    (WholeComparison K ∧ hs_point_return K) ↔
      ∃ e o g, pure_record K (pure_record (hs_dual K)
        (Thin (Links K) ∧ DistinctAxis (Links K) e ∧
          hs_geometry (Links K) e o g K (hs_dual K))) := by
  constructor
  · intro h
    obtain ⟨e,f,o,g,record⟩ := hs_point_record.mp h
    obtain ⟨r,geometry⟩ := pure_record_read (pure_record_read record)
    have s := geometry.2.1
    obtain ⟨thin,dist⟩ := (hs_name_at s).mp ⟨f,o,r⟩
    obtain ⟨first,second⟩ := au_ready (rax_solution_iff.mp s)
    exact ⟨e,o,g,pure_record_write first (pure_record_write second ⟨thin,dist,geometry⟩)⟩
  rintro ⟨e,o,g,record⟩
  obtain ⟨thin,dist,geometry⟩ := pure_record_read (pure_record_read record)
  exact hs_name_point geometry.2.1 thin dist

#print axioms hs_name_point
#print axioms hs_name_input
#print axioms hs_name_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
