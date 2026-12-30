import ThermalScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b m p u v x y z : X}

/-- When the readings agree, every pair of weights adding to the unit
    returns the common reading. -/
theorem thermal_spread_equal (w : rw_marked Q e o f M D P)
    (mp : SameRow Q m p) (ab : IntrinsicSum Q a b e)
    (ax : am_mul Q e o a m x) (by' : am_mul Q e o b p y)
    (xy : IntrinsicSum Q x y z) : SameRow Q z m := by
  have bm := am_move w by' am_refl (am_rev mp) am_refl
  exact (an_group w).single xy (ad_right w (an_group w) ab ax bm am_one_left)

/-- Test arbitrary rows as weights. The product equations themselves
    require scalar weights. Only the equal case admits all scalar pairs. -/
theorem thermal_spread_rows (w : rw_marked Q e o f M D P)
    (uv : IntrinsicSum Q u v e) (um : am_mul Q e o u m v) (vp : am_mul Q e o v p u)
    (ab : IntrinsicSum Q a b e) :
    (∃ x y, am_mul Q e o a m x ∧ am_mul Q e o b p y ∧ IntrinsicSum Q x y e) ↔
      (SameRow Q m p ∧ Aligned Q e a) ∨ (SameRow Q a u ∧ SameRow Q b v) := by
  constructor
  · rintro ⟨x,y,ax,by',xy⟩
    obtain ⟨d,ud⟩ := (an_group w).reversible.onto u a
    have bd := az_difference w ab uv ud
    have rd := az_diff_axis w (ad_axis w um) (ad_axis w ax) ud
    obtain ⟨i,dm,_⟩ := am_total w rd m
    obtain ⟨j,dp,_⟩ := am_total w rd p
    have vi := ad_right w (an_group w) ud um dm ax
    have yj := ad_right w (an_group w) bd by' dp vp
    have ij := (an_group w).cancel (az_difference w xy (an_swap w uv) vi) yj am_refl
    obtain ⟨r,mr⟩ := (an_group w).reversible.onto m p
    obtain ⟨k,dr,_⟩ := am_total w rd r
    have ko : SameRow Q k o := (an_group w).cancel (ag_distrib w mr dm dr dp)
      ((rc_add_zero w am_refl).mpr ij) am_refl
    rcases (am_zero w dr).mp ko with dz|rz
    · exact .inr ⟨am_rev ((rc_add_zero w dz).mp ud),(rc_add_zero w dz).mp bd⟩
    exact .inl ⟨(rc_add_zero w rz).mp mr,ad_axis w ax⟩
  rintro (⟨mp,ra⟩|⟨au,bv⟩)
  · have em := thermal_spread_equal w mp uv um vp (an_swap w uv)
    obtain ⟨x,ax,_⟩ := am_total w ra m
    obtain ⟨y,by',_⟩ := am_total w (az_diff_axis w ra am_unit ab) p
    have bm := am_move w by' am_refl (am_rev mp) am_refl
    exact ⟨x,y,ax,by',(ag_rows w am_refl am_refl em).mpr
      (ad_right w (an_group w) ab ax bm am_one_left)⟩
  exact ⟨v,u,am_move w um (am_rev au) am_refl am_refl,
    am_move w vp (am_rev bv) am_refl am_refl,an_swap w uv⟩

/-- The unit sum and unit output select the measured weights whenever
    the readings differ. There is no sign or order test on a trial. -/
theorem thermal_spread_trial (w : rw_marked Q e o f M D P)
    (uv : IntrinsicSum Q u v e) (um : am_mul Q e o u m v) (vp : am_mul Q e o v p u) :
    ∀ a b, Aligned Q e a → IntrinsicSum Q a b e →
      ((∃ X₁ X₂, am_mul Q e o a m X₁ ∧ am_mul Q e o b p X₂ ∧ IntrinsicSum Q X₁ X₂ e) ↔
        SameRow Q m p ∨ (SameRow Q a u ∧ SameRow Q b v)) := by
  intro a b ra ab
  refine (thermal_spread_rows w uv um vp ab).trans ?_
  constructor
  · rintro (⟨mp,_⟩|pair)
    · exact .inl mp
    exact .inr pair
  rintro (mp|pair)
  · exact .inl ⟨mp,ra⟩
  exact .inr pair

#print axioms thermal_spread_equal
#print axioms thermal_spread_rows
#print axioms thermal_spread_trial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
