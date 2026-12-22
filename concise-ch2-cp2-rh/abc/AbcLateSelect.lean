import AbcLateGap
import AbcLateRadical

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

/-- The predecessor of c supplies enough repeated twos to give
    a·R < c. Raising to T cancels the factor a^T = c exactly. -/
theorem abc_late_select (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ha : rc_count Q e o a) (ea : Smaller Q e o e a)
    (odd : ¬ CountDvd Q e o d a) (dr : rpow_at Q e o d t r)
    (rr : IntrinsicSum Q r r T) (ac : rpow_at Q e o a T c)
    (aa : am_mul Q e o a a u) (ur : Within Q e o u r)
    (hj : rc_count Q e o j) (jl : IntrinsicSum Q j e l) (Tl : Within Q e o T l) :
    AbcEarlyHeight Q e o j c := by
  obtain ⟨b,hb,nb,eb,Tb⟩ := abc_late_gap w two ha ea odd dr rr ac
  obtain ⟨n,R,L,point,aR,Lc⟩ := abc_late_radical w two ha dr rr ac hb nb eb Tb aa ur
  obtain ⟨hc,nc,_,_,hR,nR,_⟩ := abc_positive w point
  have hd := abc_leg_two_prime w two
  have hr := abc_power_count w hd.1 dr
  have nr := abc_power_live w hd.1 hd.2.1 dr
  have nT := abc_add_live w hr hr nr rr
  have hT := count_add w hr hr rr
  obtain ⟨k,hk,kT⟩ := (rc_cases hT).resolve_left nT
  have kj := abc_first_narrow_cancel w (an_swap w kT) (an_swap w jl) Tl
  apply abc_quiet_lower w hj kj
  obtain ⟨x,ck,hx,_⟩ := abc_power w hc nc hk
  obtain ⟨y,RT,hy,_⟩ := abc_power w hR nR hT
  obtain ⟨z,_,cy⟩ := cd_mul w hc hy
  obtain ⟨v,_,cx⟩ := cd_mul w hc hx
  have na : ¬ SameRow Q a o := fun ao => odd (cd_zero w hd.1 ao)
  have LT := (rpow_product w aR ac RT).mpr cy
  have zv := abc_power_strict w (count_mul w ha hR aR) (aq_live w aR na nR)
    hc nc Lc nT LT (rpow_succ ck kT cx)
  exact (abc_common_height w).mpr
    ⟨e,b,n,R,T,x,y,point,kT,ck,RT,(abc_dilate w hy hx hc nc cy cx).mpr zv⟩

#print axioms abc_late_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
