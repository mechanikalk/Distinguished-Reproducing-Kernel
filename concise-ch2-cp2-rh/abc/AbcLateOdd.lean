import AbcLateSelect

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

/-- At r ≥ Y², every positive odd count through Y supplies
    its r-th power to the same least input. -/
theorem abc_late_odd (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hY : rc_count Q e o Y)
    (dr : rpow_at Q e o d t r) (rr : IntrinsicSum Q r r T)
    (YY : am_mul Q e o Y Y U) (Ur : Within Q e o U r)
    (hj : rc_count Q e o j) (jl : IntrinsicSum Q j e l) (Tl : Within Q e o T l)
    (YW : rpow_at Q e o Y T W) (first : AbcFirstInput Q e o j W x)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (odd : ¬ CountDvd Q e o d a)
    (aY : Within Q e o a Y) (au : rpow_at Q e o a r u) :
    CountDvd Q e o u x := by
  rcases abc_order w ha (count_one w) with ae|ea
  · have ea := divisor_within w (count_one w) na ⟨a,ha,am_one_left⟩
    have eq := count_bound_antisymm w ae ea
    have unit : rpow_at Q e o e r e :=
      (rpow_count au) (fun i => rpow_at Q e o e i e)
        (fun _ io => rpow_null am_unit io am_refl)
        (fun _ _ prev step => rpow_succ prev step am_one_left)
    exact ⟨x,first.1,am_move w am_one_left (am_rev (rpow_congr w au unit eq am_refl)) am_refl am_refl⟩
  obtain ⟨b,_,aa⟩ := cd_mul w ha ha
  have hu := abc_power_count w ha au
  obtain ⟨c,hc,uu⟩ := cd_mul w hu hu
  have ac := rpow_add w au au rr uu
  have pick := abc_late_select w two ha ea odd dr rr ac aa
    (within_trans w (abc_mul_mono w ha hY aY aY aa YY) Ur) hj jl Tl
  obtain ⟨z,xx,all⟩ := (first.2.2 x first.1).mpr (cd_self w first.1)
  exact abc_fan_root w hu (abc_power_live w ha na au) first.1 first.2.1 uu xx
    (all c hc (abc_power_mono w ha hY aY ac YW) pick)

#print axioms abc_late_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
