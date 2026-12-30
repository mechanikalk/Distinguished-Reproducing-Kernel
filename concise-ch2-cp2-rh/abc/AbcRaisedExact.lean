import AbcRaisedSupport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d n r q t x y z : X}

/-- At positive degree the original product divides the raised
    product. Thus the new radical s contains r, and cancelling r
    in s ∣ rq splits q into factors u and g with s = ru and sg = rq. -/
theorem abc_raised_exact (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ht : rc_count Q e o t) (td : IntrinsicSum Q t e d)
    (ad : rpow_at Q e o a d x) (bd : rpow_at Q e o b d y) (xy : IntrinsicSum Q x y z)
    (hq : rc_count Q e o q) (cq : am_mul Q e o c q z) :
    ∃ m s h u g, AbcPoint Q e o x y z m s ∧ am_mul Q e o r q h ∧
      rc_count Q e o u ∧ am_mul Q e o r u s ∧ rc_count Q e o g ∧
      am_mul Q e o u g q ∧ am_mul Q e o s g h := by
  obtain ⟨m,s,h,raised,rq,sh⟩ := abc_raised_support w point ad bd xy hq cq
  have nr := (abc_positive w point).2.2.2.2.2.1
  obtain ⟨ha,hb,na,nb,_,_,⟨i,ab,ic⟩,rad⟩ := point
  obtain ⟨j,prod,jz⟩ := raised.2.2.2.2.2.2.1
  obtain ⟨A,at',hA,_⟩ := abc_power w ha na ht
  obtain ⟨B,bt,hB,_⟩ := abc_power w hb nb ht
  have ax : CountDvd Q e o a x := ⟨A,hA,(rpow_step w at' td).mp ad⟩
  have by' : CountDvd Q e o b y := ⟨B,hB,(rpow_step w bt td).mp bd⟩
  have ij := abc_dvd_product w ax by' ab prod
  have nm := abc_dvd_product w ij ⟨q,hq,cq⟩ ic jz
  obtain ⟨u,hu,ru⟩ := abc_divisor_radical w nm rad raised.2.2.2.2.2.2.2
  obtain ⟨g,hg,ug⟩ := abc_dvd_cancel w nr ru rq sh hu
  exact ⟨m,s,h,u,g,raised,rq,hu,ru,hg,ug,am_compose w ru ug rq⟩

#print axioms abc_raised_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
