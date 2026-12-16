import SignedPathRecovery
import SignedReport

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

/-- The output geometry uses the original compact table and its
    literal dual, with the same marked origin and unit. -/
theorem hs_path_record (r : ReturnsAt K e f o) :
    hs_path_return K ↔
      ∃ g, pure_record K (pure_record (hs_dual K)
        (hs_geometry (Links K) e o g K (hs_dual K))) :=
  (hs_path_axis r).trans (hs_heat_record r)

/-- Neither input clause names an origin, a unit or a transverse point.
    The old whole comparison still supplies the marked return. -/
theorem hs_path_input :
    (WholeComparison K ∧ hs_path_return K) ↔
      ∃ e f o g, ReturnsAt K e f o ∧
        pure_record K (pure_record (hs_dual K)
          (hs_geometry (Links K) e o g K (hs_dual K))) := by
  constructor
  · rintro ⟨whole,test⟩
    obtain ⟨e,f,o,r⟩ := comparison_one.mp whole
    obtain ⟨g,h⟩ := (hs_path_record r).mp test
    exact ⟨e,f,o,g,r,h⟩
  rintro ⟨e,f,o,g,r,h⟩
  exact ⟨datum_full r.datum,(hs_path_record r).mpr ⟨g,h⟩⟩

/-- Record both unmarked conditions and the actual recovered geometry
    under arbitrary interleavings of the two recording operations. -/
theorem hs_path_fold (whole : WholeComparison K) (test : hs_path_return K) :
    ∃ e o g, ∀ T, pure_chain K (hs_dual K)
      (WholeComparison K ∧ hs_path_return K ∧ hs_geometry (Links K) e o g K (hs_dual K)) T → T := by
  obtain ⟨e,_,o,g,r,record⟩ := hs_path_input.mp ⟨whole,test⟩
  have h := pure_record_read (pure_record_read record)
  have pair := (hs_path_pair r).mp test
  exact ⟨e,o,g,fun _ c => (au_chain_iff (rax_solution_iff.mp pair) c).mpr ⟨whole,test,h⟩⟩

/-- A total constant table passes the path test even on an inhabited
    type. It cannot have the blank origin of a marked return. -/
theorem hs_path_constant (a : X) :
    let C : X → X → X → Prop := fun _ _ z => z=a
    hs_path_return C ∧ ¬ WholeComparison C := by
  intro C
  constructor
  · intro x b c u v _ _
    refine ⟨b,a,a,rfl,rfl,?_⟩
    intro M h
    obtain ⟨j,vj⟩ := h.1.1 v
    obtain ⟨k,ak⟩ := h.1.1 a
    exact ⟨j,k,a,vj,ak,rfl,rfl⟩
  intro whole
  obtain ⟨_,_,o,r⟩ := comparison_one.mp whole
  exact r.spine.origin o (.inl ⟨a,a,rfl,fun _ => rfl⟩)

/-- Strict expansion, persistence and ordered products still leave
    an example failing to close the paths. -/
theorem hs_path_failure :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      WholeComparison K ∧ Expands K K ∧ History.Continues K e f o ∧
      joint_bound K e f o ∧ (∃ d, ordered_products r.spine d) ∧ ¬ hs_path_return K := by
  obtain ⟨X,K,e,f,o,r,grow,run,bound,prod,_,_,_,_,no⟩ := hs_heat_skew_gap
  exact ⟨X,K,e,f,o,r,datum_full r.datum,grow,run,bound,prod,
    fun test => no ((hs_path_pair r).mp test)⟩

#print axioms hs_path_record
#print axioms hs_path_input
#print axioms hs_path_fold
#print axioms hs_path_constant
#print axioms hs_path_failure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
