import OPNestIndex

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {S : X → Prop}

theorem op_nest_dodge_one (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S h v)
    (thin : ∀ p r, S p → S r → (¬ SameRow Q p r) → False) :
    Within Q e o h e := by
  refine op_row_induct prod (fun U i _ =>
    (∀ p r, U p → U r → (¬ SameRow Q p r) → False) → Within Q e o i e) ?_ ?_ thin
  · intro U i _ _ io _ _
    exact ⟨e,count_one w,an_swap w ((rc_add_zero w io).mpr am_refl)⟩
  intro U V p i j x y hit _ drop rest _ ij _ thin
  have io := (hs_row_cases w i o).resolve_right fun ni => by
    obtain ⟨r,vr⟩ := op_crowd_row rest ni
    exact thin r p ((drop r).mp vr).1 hit ((drop r).mp vr).2
  have ej := (rc_add_zero w io).mp (an_swap w ij)
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ej)⟩

/-- Removing one row leaves at most one row whenever a third
    distinct row is excluded. -/
theorem op_nest_dodge_two (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S h v)
    (thin : ∀ p r s, S p → S r → S s → (¬ SameRow Q p r) →
      (¬ SameRow Q p s) → (¬ SameRow Q r s) → False) : Within Q e o h d := by
  refine op_row_induct prod (fun U i _ =>
    (∀ p r s, U p → U r → U s → (¬ SameRow Q p r) →
      (¬ SameRow Q p s) → (¬ SameRow Q r s) → False) → Within Q e o i d) ?_ ?_ thin
  · intro U i _ _ io _ _
    exact ⟨d,rc_succ (count_one w) two,an_swap w ((rc_add_zero w io).mpr am_refl)⟩
  intro U V p i j x y hit _ drop rest _ ij _ thin
  refine (op_shift w (an_swap w ij) two).mpr (op_nest_dodge_one w rest ?_)
  intro r s vr vs rs
  obtain ⟨ur,rp⟩ := (drop r).mp vr
  obtain ⟨us,sp⟩ := (drop s).mp vs
  exact thin r s p ur us hit rs rp sp

#print axioms op_nest_dodge_one
#print axioms op_nest_dodge_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
