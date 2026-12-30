import BWReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A J R S H V U m : X}

/-- The common sum is nonnegative and its product with R is R² + J,
    which is positive. Thus the original distance admits the divisor
    test without any additional choice of sign. -/
theorem bt_original (w : rw_marked Q e o f M D P)
    (hA : rc_count Q e o A) (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (hr : ZRational Q e o R) (hU : ZRational Q e o U)
    (rs : am_mul Q e o R S J) (sum : IntrinsicSum Q R S H)
    (va : IntrinsicSum Q V A H) (mm : am_mul Q e o m m V)
    (mr : am_mul Q e o m R U) :
    ∃ g, rc_count Q e o g ∧ CountDvd Q e o g J ∧ BFBy Q e o g R := by
  have nr := fun ro => nJ ((am_zero w rs).mpr (.inl ro))
  have ar := zr_axis w hr
  have hm := bp_div w hr hU nr (aq_comm w mr ar)
  have ph := ro_add w ⟨m,zr_real w hm,mm⟩ (roc_nonnegative w hA) va
  obtain ⟨_,rr,_⟩ := am_total w ar R
  obtain ⟨_,rh,_⟩ := am_total w ar H
  have pos := ro_rise w ⟨R,zr_real w hr,rr⟩ ⟨roc_nonnegative w hJ,nJ⟩
    (ag_distrib w sum rr rs rh)
  have nh := fun ho => pos.2 ((am_zero w rh).mpr (.inr ho))
  exact bf_count w hA nr (ro_quot w ph pos.1 nh rh) rs hJ hr
    ⟨m,hm,mm⟩ (.inl ⟨H,sum,va⟩)

#print axioms bt_original
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
