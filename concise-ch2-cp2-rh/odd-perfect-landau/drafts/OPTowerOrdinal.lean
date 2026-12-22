import OPTowerBuckets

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


/-- Give each row of a product a position below the number of
    rows. The newly inserted row takes the old count. All retained
    positions are strictly below it, including after row changes. -/
theorem op_tower_ordinal {S : X → Prop} (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S i x) :
    ∃ F : X → X → Prop,
      (∀ p, S p → ∃ u, rc_count Q e o u ∧ Smaller Q e o u i ∧ F p u) ∧
      ∀ p q u v, S p → S q → F p u → F q v → SameRow Q u v → SameRow Q p q := by
  refine op_row_induct prod (fun U j _ => ∃ F : X → X → Prop,
    (∀ p, U p → ∃ u, rc_count Q e o u ∧ Smaller Q e o u j ∧ F p u) ∧
    ∀ p q u v, U p → U q → F p u → F q v → SameRow Q u v → SameRow Q p q) ?_ ?_
  · intro U j y empty _ _
    exact ⟨fun _ _ => False,fun p sp => (empty p sp).elim,
      fun p _ _ _ sp => (empty p sp).elim⟩
  rintro U V a j k y z _ _ drop rest ⟨F,place,sep⟩ jk _
  have hj := (op_row_counts w rest).1
  have lt : Smaller Q e o j k := ⟨e,count_one w,am_one_live w,jk⟩
  refine ⟨fun p u => (SameRow Q p a ∧ SameRow Q u j) ∨
    (V p ∧ Smaller Q e o u j ∧ F p u),?_,?_⟩
  · intro p sp
    rcases hs_row_cases w p a with pa|diff
    · exact ⟨j,hj,lt,.inl ⟨pa,am_refl⟩⟩
    have vp := (drop p).mpr ⟨sp,diff⟩
    obtain ⟨u,hu,uj,pu⟩ := place p vp
    obtain ⟨b,hb,_,ub⟩ := id uj
    exact ⟨u,hu,op_limit_strict w hu (rc_succ hj jk) ⟨b,hb,ub⟩ lt,.inr ⟨vp,uj,pu⟩⟩
  intro p q u v _ _ pu qv uv
  rcases pu with ⟨pa,uj⟩|⟨vp,uj,fu⟩
  · rcases qv with ⟨qa,_⟩|⟨_,vj,_⟩
    · exact am_trans pa (am_rev qa)
    exact (read_no_back w vj ⟨o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr (am_trans (am_rev uj) uv)⟩).elim
  rcases qv with ⟨_,vj⟩|⟨vq,_,fv⟩
  · exact (read_no_back w uj ⟨o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr (am_rev (am_trans uv vj))⟩).elim
  exact sep p q u v vp vq fu fv uv

#print axioms op_tower_ordinal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
