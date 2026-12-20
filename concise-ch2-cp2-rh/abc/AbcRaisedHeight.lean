import AbcSliceLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c i d x y z u v q : X}

/-- Each summand r satisfies r ≤ r^(i+1) ≤ r c^i, including r = 0.
    Add the comparisons and cancel c from the upper bound for cq. -/
theorem abc_raised_height (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (nc : ¬ SameRow Q c o)
    (ab : IntrinsicSum Q a b c) (hi : rc_count Q e o i) (id' : IntrinsicSum Q i e d)
    (ad : rpow_at Q e o a d x) (bd : rpow_at Q e o b d y)
    (xy : IntrinsicSum Q x y z) (ci : rpow_at Q e o c i u)
    (cd' : rpow_at Q e o c d v) (hq : rc_count Q e o q)
    (cq : am_mul Q e o c q z) :
    Within Q e o c z ∧ Within Q e o z v ∧ Within Q e o q u := by
  have hc := count_add w ha hb ab
  have hu := abc_power_count w hc ci
  have cu := (rpow_step w ci id').mp cd'
  have leg {r s t : X} (hr : rc_count Q e o r) (rc : Within Q e o r c)
      (rd : rpow_at Q e o r d s) (ru : am_mul Q e o r u t) :
      Within Q e o r s ∧ Within Q e o s t := by
    constructor
    · rcases hs_row_cases w r o with ro|nr
      · exact ⟨s,abc_power_count w hr rd,an_swap w ((rc_add_zero w ro).mpr am_refl)⟩
      exact abc_radix_bound w (roc_live w hi id') hr nr rd
    obtain ⟨j,_,ri,_⟩ := rpow_total w (cd_axis w hr) hi
    exact abc_mul_mono w hr hu (abc_within_self w r) (abc_power_mono w hr hc rc ri ci)
      ((rpow_step w ri id').mp rd) ru
  obtain ⟨A,_,au⟩ := cd_mul w ha hu
  obtain ⟨B,_,bu⟩ := cd_mul w hb hu
  obtain ⟨ax,xA⟩ := leg ha ⟨b,hb,ab⟩ ad au
  obtain ⟨by',yB⟩ := leg hb ⟨a,ha,an_swap w ab⟩ bd bu
  have zv := abc_slope_add w xA yB xy (ad_right w (an_group w) ab au bu cu)
  exact ⟨abc_slope_add w ax by' ab xy,zv,(abc_order w hq hu).resolve_right fun uq =>
    read_no_back w ((abc_dilate w hu hq hc nc cu cq).mp uq) zv⟩

#print axioms abc_raised_height
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
