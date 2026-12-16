import SignedMate
import RowAreaResults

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
variable {sign : Bool} {K L : X → X → X → Prop}

variable {H J R N : X → X → Prop}

theorem hs_face_order (sol : rax_solution Q e K L) : ¬ Links K e e ∧ Links L e e := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨a,b⟩ := hs_links_cells w k l
  obtain ⟨z,n⟩ := ac_marks w
  exact ⟨fun h => n ((k e e o).mp ((a e e).mp h)),(b e e).mpr ((l e e o).mpr z)⟩

theorem hs_distinct_inputs (sol : rax_solution Q e K L) : ¬ Equivalent (Links K) (Links L) :=
  fun d => (hs_face_order sol).1 ((d e e).mpr (hs_face_order sol).2)

/-- One ternary table is the only free datum. The candidate mark is
    bound here. Both placements of the table use the literal observation
    rule, and the other table is computed in each placement. -/
def hs_face (K : X → X → X → Prop) :=
  ∃ i, rw_at (Links K) i ∧
    (Concise.ContactInput.observe (Links K) i K (hs_mate K) ∨
     Concise.ContactInput.observe (Links K) i (hs_mate K) K)

theorem hs_literal_solution :
    rax_solution Q e K L ↔ rw_at Q e ∧ Concise.ContactInput.observe Q e K L := by
  refine rax_recover.trans ?_
  constructor
  · rintro ⟨⟨o,f,M,D,P,w⟩,h⟩
    exact ⟨⟨o,f,M,D,P,w⟩,(rax_literal w).mpr h⟩
  rintro ⟨⟨o,f,M,D,P,w⟩,h⟩
  exact ⟨⟨o,f,M,D,P,w⟩,(rax_literal w).mp h⟩

theorem hs_face_runs :
    hs_face K ↔ ∃ i, rax_solution (Links K) i K (hs_mate K) ∨
                      rax_solution (Links K) i (hs_mate K) K := by
  constructor
  · rintro ⟨i,w,h|h⟩
    · exact ⟨i,.inl (hs_literal_solution.mpr ⟨w,h⟩)⟩
    exact ⟨i,.inr (hs_literal_solution.mpr ⟨w,h⟩)⟩
  rintro ⟨i,h|h⟩
  · obtain ⟨w,k⟩ := hs_literal_solution.mp h
    exact ⟨i,w,.inl k⟩
  obtain ⟨w,k⟩ := hs_literal_solution.mp h
  exact ⟨i,w,.inr k⟩

theorem hs_face_of (sol : rax_solution Q e K L) : hs_face K ∧ hs_face L := by
  obtain ⟨h,g⟩ := hs_mate_return sol
  exact ⟨hs_face_runs.mpr ⟨e,.inl h⟩,hs_face_runs.mpr ⟨e,.inr g⟩⟩

/-- Forgetting either face and the original marks is lossless as an
    existence test. The reverse implication uses no external witness. -/
theorem hs_face_iff :
    hs_face K ↔ ∃ Q e L, rax_solution Q e K L ∨ rax_solution Q e L K := by
  constructor
  · intro h
    obtain ⟨i,r⟩ := hs_face_runs.mp h
    exact ⟨Links K,i,hs_mate K,r⟩
  rintro ⟨_,_,_,s|s⟩
  · exact (hs_face_of s).1
  exact (hs_face_of s).2

theorem hs_face_unit (h : hs_face K) : ∃ i, hs_unit K i := by
  obtain ⟨i,s|s⟩ := hs_face_runs.mp h
  · exact ⟨i,(hs_common_unit s).1.mpr am_refl⟩
  exact ⟨i,(hs_common_unit s).2.mpr am_refl⟩

/-- The diagonal incidence at any recovered unit decides the order
    constructively. This works in the presence of repeated names. -/
theorem hs_face_at (h : hs_face K) (u : hs_unit K i) :
    (¬ Links K i i ∧ rax_solution (Links K) i K (hs_mate K)) ∨
    (Links K i i ∧ rax_solution (Links K) i (hs_mate K) K) := by
  obtain ⟨_,s|s⟩ := hs_face_runs.mp h
  · have r := hs_rebase_solution s ((hs_common_unit s).1.mp u)
    exact .inl ⟨(hs_face_order r).1,r⟩
  have r := hs_rebase_solution s ((hs_common_unit s).2.mp u)
  exact .inr ⟨(hs_face_order r).2,r⟩

theorem hs_face_cycle (h : hs_face K) :
    hs_face (hs_mate K) ∧ ¬ Equivalent (Links K) (Links (hs_mate K)) ∧
    (∀ i, hs_unit K i ↔ hs_unit (hs_mate K) i) ∧
    (∀ x y z, hs_mate (hs_mate K) x y z ↔ K x y z) := by
  obtain ⟨i,s|s⟩ := hs_face_runs.mp h
  · exact ⟨(hs_face_of s).2,hs_distinct_inputs s,fun _ =>
      (hs_common_unit s).1.trans (hs_common_unit s).2.symm,(hs_mates s).2⟩
  exact ⟨(hs_face_of s).1,fun d => hs_distinct_inputs s d.reverse,fun _ =>
    (hs_common_unit s).2.trans (hs_common_unit s).1.symm,(hs_mates s).1⟩

#print axioms hs_face_order
#print axioms hs_distinct_inputs
#print axioms hs_face
#print axioms hs_literal_solution
#print axioms hs_face_runs
#print axioms hs_face_of
#print axioms hs_face_iff
#print axioms hs_face_unit
#print axioms hs_face_at
#print axioms hs_face_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
