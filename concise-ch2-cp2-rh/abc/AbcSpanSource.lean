import AbcSpanBound
import AbcSpanBernoulli

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c l d u v m x y z : X}

/-- At scale m = d^d c^l choose q = dc and p+a = q.
    The upper power is mc. The power gap is at most ma, so the
    lower power reaches mb and the allowance per step is m. -/
theorem abc_span_source (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (hb : rc_count Q e o b)
    (ab : IntrinsicSum Q a b c) (hl : rc_count Q e o l) (ld : IntrinsicSum Q l e d)
    (dd' : rpow_at Q e o d d u) (cl : rpow_at Q e o c l v)
    (uv : am_mul Q e o u v m) (ma : am_mul Q e o m a x)
    (mb : am_mul Q e o m b y) (mc : am_mul Q e o m c z) :
    AbcPowerSpan Q e o x y z d m := by
  have hc := count_add w ha hb ab
  have hd := rc_succ hl ld
  obtain ⟨q,_,dc⟩ := cd_mul w hd hc
  obtain ⟨p,hp,ap⟩ := abc_mul_mono w (count_one w) hc
    ⟨l,hl,an_swap w ld⟩ ⟨b,hb,ab⟩ am_one_left dc
  have pa := an_swap w ap
  obtain ⟨D',_,dl,_⟩ := rpow_total w (cd_axis w hd) hl
  obtain ⟨V,hV,Dv⟩ := cd_mul w (abc_power_count w hd dl) (abc_power_count w hc cl)
  have qv := (rpow_product w dc dl cl).mpr Dv
  obtain ⟨M',_,dV⟩ := cd_mul w hd hV
  have mM := am_assoc w ((rpow_step w dl ld).mp dd') Dv uv dV
  have dv := am_move w dV am_refl am_refl (am_rev mM)
  have axis := cd_axis w hc
  have qV := am_compose w (aq_comm w dc axis) dv (aq_comm w mc axis)
  have qz := rpow_succ qv ld qV
  obtain ⟨P',_,pp,_⟩ := rpow_total w (cd_axis w hp) hd
  refine ⟨p,q,a,P',z,x,hp,ha,na,pa,pp,qz,?_,abc_within_self w z,
    aq_comm w ma (cd_axis w ha),abc_within_self w x⟩
  have group := an_group w
  obtain ⟨t,px⟩ := group.reversible.toProbeSum.total P' x
  obtain ⟨g,hg,zg⟩ := abc_span_bernoulli w ha hp pa hl ld pp qz qv dv ma px
  obtain ⟨s,yg⟩ := group.reversible.toProbeSum.total y g
  have xs := az_rotate w (ag_distrib w ab ma mb mc) yg zg
  have sp := group.cancel xs (an_swap w px) am_refl
  exact ⟨g,hg,(ag_rows w am_refl am_refl sp).mp yg⟩

#print axioms abc_span_source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
