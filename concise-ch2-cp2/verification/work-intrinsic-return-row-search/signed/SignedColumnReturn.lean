import SignedColumnRule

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
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}

open Concise.ContactInput (edgeReturn)

/-- No comparison with a prior solution occurs on the right. -/
theorem hs_column_return :
    rax_solution Q e K L ↔ ∃ o f M D P, rw_marked Q e o f M D P ∧
      hs_column_rule Q e o K ∧ (∀ x y z, L x y z ↔ hs_dual K x y z) := by
  refine hs_lengths_return.trans ?_
  constructor
  · rintro ⟨o,f,M,D,P,w,k,l⟩
    exact ⟨o,f,M,D,P,w,(hs_column_select w).mpr
      (fun x y z => (k x y z).trans (hs_lengths_exact w)),l⟩
  rintro ⟨o,f,M,D,P,w,k,l⟩
  exact ⟨o,f,M,D,P,w,
    fun x y z => ((hs_column_select w).mp k x y z).trans (hs_lengths_exact w).symm,l⟩

/-- The two directions force opposite unit loops. A proposed partner
    must come back from its own dual, since testing just its dual
    would not specify the original table. -/
theorem hs_column_face :
    hs_face K ↔ ∃ e o f M D P, rw_marked (Links K) e o f M D P ∧
      (hs_column_rule (Links K) e o K ∨
        (hs_column_rule (Links K) e o (hs_dual K) ∧
          ∀ x y z, K x y z ↔ hs_dual (hs_dual K) x y z)) := by
  constructor
  · intro h
    obtain ⟨e,s|s⟩ := hs_face_runs.mp h
    · obtain ⟨o,f,M,D,P,w,k,_⟩ := hs_column_return.mp s
      exact ⟨e,o,f,M,D,P,w,.inl k⟩
    have back : rax_solution (Links K) e (hs_dual K) K :=
      hs_replace_tables s (hs_group_duality s).2 (fun _ _ _ => Iff.rfl)
    obtain ⟨o,f,M,D,P,w,l⟩ := hs_column_return.mp back
    exact ⟨e,o,f,M,D,P,w,.inr l⟩
  rintro ⟨e,o,f,M,D,P,w,k|l⟩
  · have s : rax_solution (Links K) e K (hs_dual K) :=
      hs_column_return.mpr ⟨o,f,M,D,P,w,k,fun _ _ _ => Iff.rfl⟩
    exact (hs_face_of s).1
  have s : rax_solution (Links K) e (hs_dual K) K :=
    hs_column_return.mpr ⟨o,f,M,D,P,w,l⟩
  exact (hs_face_of s).2

theorem hs_column_input :
    edgeReturn Q ↔ ∃ K e o f M D P, Equivalent Q (Links K) ∧ rw_marked (Links K) e o f M D P ∧
      (hs_column_rule (Links K) e o K ∨
        (hs_column_rule (Links K) e o (hs_dual K) ∧
          ∀ x y z, K x y z ↔ hs_dual (hs_dual K) x y z)) := by
  refine hs_face_input.trans ?_
  constructor
  · rintro ⟨K,h,d⟩
    obtain ⟨e,o,f,M,D,P,w,k⟩ := hs_column_face.mp h
    exact ⟨K,e,o,f,M,D,P,d,w,k⟩
  rintro ⟨K,e,o,f,M,D,P,d,w,k⟩
  exact ⟨K,hs_column_face.mpr ⟨e,o,f,M,D,P,w,k⟩,d⟩

/-- Include the original input relation and both decoded polarities.
    The tests use no chosen mark, while scalar names use e. -/
theorem hs_all_transport (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (∀ T, (hs_transport Q T ↔ hs_transport (Links K) T) ∧
      (hs_transport Q T ↔ hs_transport (Links L) T)) ∧
    ∀ x y a, (ap_value Q e o x y a ↔ hs_label (Links K) e x y a) ∧
      (ap_value Q e o x y a ↔ hs_label (Links L) e x y a) := by
  have s : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  obtain ⟨k,l⟩ := hs_both_inputs s
  have left := hs_transport_agree w first second k
  have right := hs_transport_agree w first second l
  exact ⟨fun T => ⟨left.1 T,right.1 T⟩,fun x y a => ⟨left.2 x y a,right.2 x y a⟩⟩

#print axioms hs_column_return
#print axioms hs_column_face
#print axioms hs_column_input
#print axioms hs_all_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
