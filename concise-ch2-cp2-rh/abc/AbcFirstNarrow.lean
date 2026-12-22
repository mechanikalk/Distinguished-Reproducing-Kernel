import AbcColumnContrast

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g l m p r u v y z : X}

/-- Removing the same summand preserves the witnessing gap. -/
theorem abc_first_narrow_cancel (w : rw_marked Q e o f M D P)
    (ag : IntrinsicSum Q a g b) (au : IntrinsicSum Q a u c)
    (bc : Within Q e o b c) : Within Q e o g u := by
  obtain ⟨t,ht,bt⟩ := bc
  obtain ⟨x,gt⟩ := (an_group w).reversible.toProbeSum.total g t
  have xu := (an_group w).cancel (az_rotate w ag gt bt) au am_refl
  exact ⟨t,ht,(ag_rows w am_refl am_refl xu).mp gt⟩

/-- If (d + 1) p y ≤ c, the gap g between the two powers satisfies
    (d + 1) g ≤ z^p = u + g. The spacing bound includes y = 0. -/
theorem abc_first_narrow (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hy : rc_count Q e o y) (add : IntrinsicSum Q c y z)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e l)
    (lp : am_mul Q e o l p m) (my : am_mul Q e o m y r)
    (rc : Within Q e o r c) (cp : rpow_at Q e o c p u) (zp : rpow_at Q e o z p v) :
    ∃ g a, rc_count Q e o g ∧ IntrinsicSum Q u g v ∧ am_mul Q e o d g a ∧
      Within Q e o a u := by
  have hz := count_add w hc hy add
  have cz : Within Q e o c z := ⟨y,hy,add⟩
  obtain ⟨g,hg,ug⟩ := abc_power_mono w hc hz cz cp zp
  obtain ⟨t,ht,tp⟩ := (rc_cases hp).resolve_left np
  obtain ⟨K,zt,hK,_,_⟩ := abc_power w hz (abc_add_live w hc hy nc add) ht
  obtain ⟨B,hB,pK⟩ := cd_mul w hp hK
  obtain ⟨U,hU,By⟩ := cd_mul w hB hy
  obtain ⟨T,uU⟩ := (an_group w).reversible.toProbeSum.total u U
  have vT := abc_span_bernoulli w hy hc add ht tp cp zp zt pK By uU
  have gU := abc_first_narrow_cancel w ug uU vT
  have hl := rc_succ hd de
  obtain ⟨A,_,lg⟩ := cd_mul w hl hg
  obtain ⟨J,_,lU⟩ := cd_mul w hl hU
  have AJ := abc_mul_mono w hl hU (abc_within_self w l) gU lg lU
  obtain ⟨H,_,lB⟩ := cd_mul w hl hB
  have mK := am_compose w lp pK lB
  have Hy := am_compose w lB By lU
  have Kr := raq_cross w (aq_comm w my (cd_axis w hy)) (aq_comm w mK (cd_axis w hK))
    (aq_comm w Hy (cd_axis w hy))
  have Jv := abc_mul_mono w hK hz (abc_within_self w K) (within_trans w rc cz) Kr
    (aq_comm w ((rpow_step w zt tp).mp zp) (cd_axis w hK))
  obtain ⟨a,_,dg⟩ := cd_mul w hd hg
  have ag := ad_right w (an_group w) de dg am_one_left lg
  exact ⟨g,a,hg,ug,dg,abc_first_narrow_cancel w (an_swap w ag) (an_swap w ug)
    (within_trans w AJ Jv)⟩

#print axioms abc_first_narrow_cancel
#print axioms abc_first_narrow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
