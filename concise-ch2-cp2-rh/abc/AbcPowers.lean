import CountReturn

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

theorem abc_power_count (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a)
    (ax : rpow_at Q e o a k x) : rc_count Q e o x :=
  ax.2 (fun _ t => rc_count Q e o t)
    (fun _ _ _ te => count_move w (count_one w) (am_rev te))
    (fun _ _ _ _ ih _ mul => count_mul w ha ih mul)

/-- Every power of a positive count is a positive count, uniquely up to
    agreement of rows. This includes the zero exponent. -/
theorem abc_power (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (hk : rc_count Q e o k) :
    ∃ x, rpow_at Q e o a k x ∧ rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
      ∀ y, rpow_at Q e o a k y → SameRow Q x y := by
  obtain ⟨x,_,ax,_⟩ := rpow_total w (cd_axis w ha) hk
  refine ⟨x,ax,abc_power_count w ha ax,?_,fun _ => rpow_unique w ax⟩
  exact ax.2 (fun _ t => ¬ SameRow Q t o)
    (fun _ _ _ te to' => am_one_live w (am_trans (am_rev te) to'))
    (fun _ _ _ _ live _ mul => aq_live w mul na live)

/-- For a+r=b and x+s=y, the gap from ax to by splits as as+ry.
    Both summands are counts. -/
theorem abc_mul_mono (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hy : rc_count Q e o y)
    (ab : Within Q e o a b) (xy : Within Q e o x y)
    (ax : am_mul Q e o a x u) (by' : am_mul Q e o b y v) :
    Within Q e o u v := by
  obtain ⟨r,hr,ar⟩ := ab
  obtain ⟨s,hs,xs⟩ := xy
  obtain ⟨t,_,ay⟩ := cd_mul w ha hy
  obtain ⟨p,hp,as'⟩ := cd_mul w ha hs
  obtain ⟨q,hq,ry⟩ := cd_mul w hr hy
  exact within_trans w (show Within Q e o u t from ⟨p,hp,ag_distrib w xs ax as' ay⟩)
    ⟨q,hq,ad_right w (an_group w) ar ay ry by'⟩

/-- Compare the two power graphs along the same exponent steps. -/
theorem abc_power_mono (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : Within Q e o a b)
    (ax : rpow_at Q e o a k x) (by' : rpow_at Q e o b k y) :
    Within Q e o x y := by
  refine rpow_induct ax (fun j u => ∀ v, rpow_at Q e o b j v → Within Q e o u v)
    ?_ ?_ y by'
  · intro j u jo ue v bv
    have ve := (rpow_zero_iff w (cd_axis w hb) jo).mp bv
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ue (am_rev ve))⟩
  intro j l u t au ih jl at' v bv
  obtain ⟨s,_,bs,_⟩ := rpow_total w (cd_axis w hb) (rpow_count au)
  exact abc_mul_mono w ha (abc_power_count w hb bs) ab (ih s bs) at' ((rpow_step w bs jl).mp bv)

/-- A positive smaller base puts the unit below the larger base.
    Compare 1 times the first power with one further step of the second. -/
theorem abc_power_step (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (na : ¬ SameRow Q a o)
    (ab : Within Q e o a b) (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l)
    (ax : rpow_at Q e o a k x) (by' : rpow_at Q e o b l y) :
    Within Q e o x y := by
  obtain ⟨r,hr,re⟩ := (rc_cases ha).resolve_left na
  have eb := within_trans w (show Within Q e o e a from ⟨r,hr,an_swap w re⟩) ab
  obtain ⟨v,_,bv,_⟩ := rpow_total w (cd_axis w hb) hk
  exact abc_mul_mono w (count_one w) (abc_power_count w hb bv) eb
    (abc_power_mono w ha hb ab ax bv) am_one_left ((rpow_step w bv kl).mp by')

#print axioms abc_power_count
#print axioms abc_power
#print axioms abc_mul_mono
#print axioms abc_power_mono
#print axioms abc_power_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
