import AbcSlopeLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n r T p m s j R S H U V W : X}

/-- Scaling the cost divisibility by j^m gives (js)^m ∣ (jT)^m ab.
    The two summands are each at most c, so ab is at most c². -/
theorem abc_output_cost (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (hT : rc_count Q e o T) (nT : ¬ SameRow Q T o)
    (ab : am_mul Q e o a b p) (cost : AbcCost Q e o m p T s)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (jT : am_mul Q e o j T R) (js : am_mul Q e o j s S)
    (cc : am_mul Q e o c c H) (Sm : rpow_at Q e o S m U)
    (Rm : rpow_at Q e o R m V) (VH : am_mul Q e o V H W) :
    Within Q e o U W := by
  obtain ⟨ha,hb,na,nb,_,sum,_⟩ := point
  obtain ⟨hs,_,x,y,z,sx,Ty,yp,_,xz⟩ := cost
  obtain ⟨J,jm,hJ,_⟩ := abc_power w hj nj (rpow_count Sm)
  have Jx := (rpow_product w js jm sx).mp Sm
  have Jy := (rpow_product w jT jm Ty).mp Rm
  have hz := count_mul w (abc_power_count w hT Ty) (count_mul w ha hb ab) yp
  obtain ⟨d,_,Jz⟩ := cd_mul w hJ hz
  have Vp := am_compose w Jy yp Jz
  have hV := abc_power_count w (count_mul w hj hT jT) Rm
  have nV := abc_power_live w (count_mul w hj hT jT) (aq_live w jT nj nT) Rm
  have Ud := divisor_within w (count_mul w hJ (abc_power_count w hs sx) Jx)
    (aq_live w Vp nV (aq_live w ab na nb)) (abc_dvd_product w (cd_self w hJ) xz Jx Jz)
  have hc := count_add w ha hb sum
  have pH := abc_mul_mono w ha hc ⟨b,hb,sum⟩ ⟨a,ha,an_swap w sum⟩ ab cc
  exact within_trans w Ud (abc_mul_mono w hV (count_mul w hc hc cc)
    (abc_within_self w V) pH Vp VH)

#print axioms abc_output_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
