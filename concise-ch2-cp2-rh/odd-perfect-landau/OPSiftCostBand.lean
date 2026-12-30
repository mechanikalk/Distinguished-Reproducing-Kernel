import OPSiftThin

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

/-- Split off the last label as in the crowd comparison. When
    three distinct marks cannot share a label, removing that label
    costs at most two marks. -/
theorem op_sift_cost_band {B : X} {S : X → Prop} {T : X → X → Prop}
    (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hB : rc_count Q e o B) (db : am_mul Q e o d B j)
    (prod : OPRowProduct Q e o S i y)
    (resp : ∀ p a b, T p a → SameRow Q a b → T p b)
    (thin : ∀ l p r s, T p l → T r l → T s l →
      (¬ SameRow Q p r) → (¬ SameRow Q p s) → (¬ SameRow Q r s) → False)
    (labels : ∀ p, S p → ∃ l, OPResidueBand Q e o B l ∧ T p l) : Within Q e o i j := by
  refine rc_induct hB (fun b => ∀ j i y (U : X → Prop),
    am_mul Q e o d b j → OPRowProduct Q e o U i y →
    (∀ p, U p → ∃ l, OPResidueBand Q e o b l ∧ T p l) → Within Q e o i j)
    ?_ ?_ j i y S db prod labels
  · intro b bo j i y U db prod labels
    have jo := (am_zero w db).mpr (.inr bo)
    have io := (hs_row_cases w i o).resolve_right fun ni => by
      obtain ⟨p,up⟩ := op_crowd_row prod ni
      obtain ⟨l,⟨hl,nl,g,hg,lg⟩,_⟩ := labels p up
      exact nl (ro_proper w (roc_nonnegative w hl) (roc_nonnegative w hg)
        ((ag_rows w am_refl am_refl bo).mp lg)).1
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans io (am_rev jo))⟩
  intro a b ha ih ab j i y U db prod labels
  have pick : ∀ p, U p → T p b ∨ ∃ l, OPResidueBand Q e o a l ∧ T p l := by
    intro p up
    obtain ⟨l,band,hit⟩ := labels p up
    rcases hs_row_cases w l b with eq|diff
    · exact .inl (resp p l b hit eq)
    exact .inr ⟨l,(op_band_remove w ab).mpr ⟨band,diff⟩,hit⟩
  obtain ⟨V,R,k,h,x,z,kh,first,rest,left,right⟩ := op_crowd_split w prod pick
  have kd := op_nest_dodge_two w two first (fun p r s vp vr vs =>
    thin b p r s (left p vp).2 (left r vr).2 (left s vs).2)
  have hd := rc_succ (count_one w) two
  obtain ⟨u,_,da⟩ := cd_mul w hd ha
  have hu := ih u h z R da rest (fun p rp => (right p rp).2)
  exact op_limit_add w hu kd (an_swap w kh)
    (ag_distrib w ab da (am_one_right w (cd_axis w hd)) db)

#print axioms op_sift_cost_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
