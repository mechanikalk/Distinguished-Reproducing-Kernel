import AbcRayLaws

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
variable {A B C E F H I J K L R S T U V W Y Z : X}

/-- Raise each of the original coprime factors, using its own
    inner branch at the same degree. The square of that power
    occurs as a selected height. A positive passing input must
    contain the product of the unsquared powers. -/
theorem abc_layer_product (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hl : rc_count Q e o l) (hY : rc_count Q e o Y) (hr : rc_count Q e o r)
    (prod : AbcFirstProduct Q e o d J u Y B) (rr : IntrinsicSum Q r r T)
    (grow : AbcFirstGrowth Q e o d t J l T m) (lj : Within Q e o l j)
    (YW : rpow_at Q e o Y T W)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (pass : AbcFirstPass Q e o j W x)
    (Br : rpow_at Q e o B r Z) : CountDvd Q e o Z x := by
  obtain ⟨N,xx,cover⟩ := pass
  refine prod (fun b => ∀ z, rpow_at Q e o b r z → CountDvd Q e o z x) ?_ ?_ Z Br
  · intro z ez
    have ee : rpow_at Q e o e r e :=
      hr (fun i => rpow_at Q e o e i e)
        (fun _ io => rpow_null am_unit io am_refl)
        (fun _ _ prev step => rpow_succ prev step am_one_left)
    exact ⟨x,hx,am_move w am_one_left (rpow_unique w ee ez) am_refl am_refl⟩
  intro a b c h s point _ cY hh nh cop ih ch z sz
  have original := point
  obtain ⟨_,_,_,pt,_⟩ := point
  obtain ⟨hc,nc,_⟩ := abc_positive w pt
  obtain ⟨p,cp,hp,np,_⟩ := abc_power w hc nc hr
  obtain ⟨q,hq',hq,_,_⟩ := abc_power w hh nh hr
  obtain ⟨v,hv,pp⟩ := cd_mul w hp hp
  have cv := rpow_add w cp cp rr pp
  obtain ⟨_,_,next⟩ := grow.1 a b c v original cv
  have selected := abc_quiet_lower w hj lj (abc_first_pick w hl next)
  have px := abc_fan_root w hp np hx nx pp xx
    (cover v hv (abc_power_mono w hc hY cY cv YW) selected)
  have hp' := abc_first_power_coprime w nh hc cop cp
  have pq := abc_first_power_coprime w np hh (fun i hi ip ih' => hp' i hi ih' ip) hq'
  exact crt_product_dvd w hp hq ((rpow_product w ch cp hq').mp sz) pq px (ih q hq')

#print axioms abc_layer_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
