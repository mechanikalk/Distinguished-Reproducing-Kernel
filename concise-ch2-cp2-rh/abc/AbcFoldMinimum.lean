import AbcFoldMinimumTest

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d j m : X}

/-- Scan up to the previously constructed period. At each stage either
    the first positive return is known or all positive rows so far fail. -/
theorem abc_fold_minimum_first (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m) :
    ∃ d, rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ AbcFoldPeriod Q e o m d ∧
      ∀ j, rc_count Q e o j → (¬ SameRow Q j o) → Smaller Q e o j d →
        ¬ AbcFoldPeriod Q e o m j := by
  let First := ∃ d, rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ AbcFoldPeriod Q e o m d ∧
    ∀ j, rc_count Q e o j → (¬ SameRow Q j o) → Smaller Q e o j d →
      ¬ AbcFoldPeriod Q e o m j
  let NoneYet := fun a => ∀ j, rc_count Q e o j → Within Q e o j a →
    (¬ SameRow Q j o) → ¬ AbcFoldPeriod Q e o m j
  obtain ⟨t,ht,nt,hit⟩ := abc_fold_period w hm
  have scan : First ∨ NoneYet t := by
    refine rc_induct ht (fun a => First ∨ NoneYet a) ?_ ?_
    · intro a ao
      right
      rintro j hj ⟨v,hv,jv⟩ nj _
      exact nj (ro_proper w (roc_nonnegative w hj) (roc_nonnegative w hv)
        ((ag_rows w am_refl am_refl ao).mp jv)).1
    intro a b ha prev ab
    rcases prev with done'|below
    · exact .inl done'
    have hb := rc_succ ha ab
    rcases abc_fold_minimum_decide w hm hb with good|bad
    · exact .inl ⟨b,hb,roc_live w ha ab,good,
        fun j hj nj jb => below j hj (abc_radix_previous w ab jb) nj⟩
    right
    intro j hj jb nj yes
    rcases abc_order w hb hj with bj|lt
    · have eq := count_bound_antisymm w bj jb
      exact bad (fun n x y hn nn nm hx cop xb =>
        yes n x y hn nn nm hx cop (rpow_move w xb am_refl eq am_refl))
    exact below j hj (abc_radix_previous w ab lt) nj yes
  exact scan.resolve_right (fun none => none t ht (abc_within_self w t) nt hit)

/-- The return at d persists at every multiple, including zero. -/
theorem abc_fold_minimum_multiple (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (period : AbcFoldPeriod Q e o m d)
    (dj : CountDvd Q e o d j) : AbcFoldPeriod Q e o m j := by
  obtain ⟨k,hk,dk⟩ := dj
  intro n x y hn nn nm hx cop xj
  obtain ⟨a,_,xd,_⟩ := rpow_total w (cd_axis w hx) hd
  have ae := period n x a hn nn nm hx cop xd
  obtain ⟨b,_,ak,_⟩ := rpow_total w (rpow_axis w xd) hk
  have ay := rpow_move w ak am_refl am_refl (rpow_unique w (abc_power_iterate w xd ak dk) xj)
  refine rpow_induct ay (fun _ u => CongruentCount Q e o n u e) ?_ ?_
  · intro _ _ _ ue
    exact residue_symm (residue_of_row w hn nn (count_one w) (am_rev ue))
  intro _ _ _ _ _ ih _ av
  exact residue_mul w hn nn ae ih av am_one_left

/-- Divide any other return index by the first positive one.
    Cancelling the returning power at the multiple makes the remainder
    a simultaneous return. Minimality forces it to be zero. -/
theorem abc_fold_minimum (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m) :
    ∃ d, rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ AbcFoldPeriod Q e o m d ∧
      ∀ j, rc_count Q e o j → (AbcFoldPeriod Q e o m j ↔ CountDvd Q e o d j) := by
  obtain ⟨d,hd,nd,period,first⟩ := abc_fold_minimum_first w hm
  refine ⟨d,hd,nd,period,?_⟩
  intro j hj
  refine ⟨?_,abc_fold_minimum_multiple w hd period⟩
  intro other
  obtain ⟨q,r,hq,hr,rd,t,dq,tr⟩ := residue_exists w hj hd nd
  rcases hs_row_cases w r o with ro|nr
  · exact ⟨q,hq,am_move w dq am_refl am_refl ((rc_add_zero w ro).mp tr)⟩
  have pt := abc_fold_minimum_multiple w hd period (show CountDvd Q e o d t from ⟨q,hq,dq⟩)
  refine (first r hr nr rd ?_).elim
  intro n x y hn nn nm hx cop xr
  obtain ⟨u,_,xt,_⟩ := rpow_total w (cd_axis w hx) (count_mul w hd hq dq)
  obtain ⟨v,_,xj,_⟩ := rpow_total w (cd_axis w hx) hj
  have uv := residue_trans w hn (pt n x u hn nn nm hx cop xt)
    (residue_symm (other n x v hn nn nm hx cop xj))
  exact abc_fold_period_cancel w hn nn hx cop xt (abc_power_count w hx xr)
    ((rpow_add_iff w xt xr tr).mp xj) uv

#print axioms abc_fold_minimum_first
#print axioms abc_fold_minimum_multiple
#print axioms abc_fold_minimum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
