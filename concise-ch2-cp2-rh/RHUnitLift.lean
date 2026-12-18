import Reconstruction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a x y : X} {K : X → X → X → Prop} {R : X → X → Prop}

/-- The scalar coordinate stays on the same aligned row, even when
    representatives change. This includes the zero scalar row. -/
theorem unit_lift_aligned {A U : X × X}
    (h : hs_extend Q e (SameRow Q) R A U) : Aligned Q e A.1 ∧ Aligned Q e U.1 :=
  ⟨h.1,am_along h.1 h.2.1⟩

theorem unit_lift_at (ra : Aligned Q e a) :
    hs_extend Q e (SameRow Q) R (a,x) (a,y) ↔ R x y :=
  ⟨fun h => h.2.2,fun h => ⟨ra,am_refl,h⟩⟩

/-- A compact table action lifts to both homogeneous forms at once.
    The partner comparisons follow from the compact ones. Both coverage
    statements hold before closing the relation under changes of name. -/
theorem unit_lift (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (act : TableAction K R) :
    hs_defined Q e (hs_extend Q e (SameRow Q) R) ∧
    hs_onto Q e (hs_extend Q e (SameRow Q) R) ∧
    (∀ sign, hs_preserves Q e o sign (hs_extend Q e (SameRow Q) R)) ∧
    (∀ x y, hs_extend Q e (SameRow Q) R (e,x) (e,y) ↔ R x y) := by
  refine ⟨hs_extend_total act.total (fun a _ => ⟨a,am_refl⟩),?_,?_,fun _ _ => unit_lift_at am_unit⟩
  · intro U ru
    obtain ⟨x,xu⟩ := act.onto U.2
    exact ⟨(U.1,x),ru,ru,am_refl,xu⟩
  have l' : ∀ x y z, ac_partner Q e o x y z ↔ ac_partner Q e o x y z := fun _ _ _ => Iff.rfl
  refine (hs_table_iff w k' l' act.total).mp (hs_both_from_one w k' l' act.total (.inl ?_))
  intro x y u v xu yv
  obtain ⟨z,h,_⟩ := (ac_total w x y).1
  have hz := (k' x y z).mpr h
  exact ⟨z,hz,(act.compares xu yv z).mp hz⟩

#print axioms unit_lift_aligned
#print axioms unit_lift_at
#print axioms unit_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
