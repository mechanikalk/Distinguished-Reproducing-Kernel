import OPDonorGap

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

/-- If a divides (p+1)v and σ(a) = pj with j dividing v, then a ≤ jv.
    With no return from p+1 the power already divides v. -/
theorem op_donor_weight (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o) (div : CountDvd Q e o j v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z)
    (az : CountDvd Q e o a z) (jv : am_mul Q e o j v u) : Within Q e o a u := by
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨i,hi,ji⟩ := div
  rcases cd_decide w hr.1 (rc_succ hp.1 pe) with rq|miss
  · obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
    have nl : ¬ SameRow Q l o := fun lo =>
      hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
    obtain ⟨s,hs,se⟩ := (rc_cases hl).resolve_left nl
    have ns : ¬ SameRow Q s o := by
      intro so
      have el := (rc_add_zero w so).mp (an_swap w se)
      exact odd (cd_move w (cd_self w (rc_succ (count_one w) two)) am_refl
        ((an_group w).single ((ag_rows w el am_refl am_refl).mp two) le))
    obtain ⟨x,_,lb⟩ := cd_mul w hl hb
    obtain ⟨y,_,ra⟩ := cd_mul w hr.1 ha
    have xe := op_geometric w hr pow power le ra lb
    have lj := op_donor_back w hr ha hb hj hp pj pe rq le lb ra xe
    exact op_donor_gap w hr ha hp hj pj hv nv hi ji pe qv az hl
      ⟨s,hs,ns,an_swap w se⟩ lj lb ra xe jv
  have av := op_power_cancel w hr pow (rc_succ hp.1 pe) hv miss qv az
  have nj : ¬ SameRow Q j o := fun jo => nv ((am_zero w ji).mpr (.inl jo))
  exact within_trans w (divisor_within w ha nv av)
    (divisor_within w hv (aq_live w jv nj nv) ⟨j,hj,aq_comm w jv (cd_axis w hv)⟩)

/-- The donor exists in the complementary scan and its entire sum
    divides that scan. Cancel the shared p to recover j dividing v. -/
theorem op_donor_compare (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (base : DivisorRead Q e o m c s) (odd : ¬ CountDvd Q e o d m)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (pv : am_mul Q e o p v s) (pe : IntrinsicSum Q p e q)
    (qv : am_mul Q e o q v z) (mm : IntrinsicSum Q m m z)
    (dp : am_mul Q e o d p x) (tv : am_mul Q e o t v y) : Smaller Q e o x y := by
  obtain ⟨r,k,a,h,b,hr,rm,_,tk,pow,power,j,hj,pj⟩ := op_donor w base hp ⟨v,hv,pv⟩
  have miss : ¬ CountDvd Q e o d r := fun dr => odd (cd_trans w dr rm)
  have hb := (count_read_counts w power.2).2.2
  have bs := op_donor_return w base hr tk pow power (cd_self w hb)
  have div := op_unscale w hp.2.1 hj pj pv bs
  have am := (multiplicity_power_test w hr tk pow).mpr
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  obtain ⟨u,_,jv⟩ := cd_mul w hj hv
  have au := op_donor_weight w two hr miss pow power hp hj pj hv nv div pe qv (cd_add w am am mm) jv
  exact op_donor_ratio w two three hr miss pow power hp hj pj hv jv au dp tv

#print axioms op_donor_weight
#print axioms op_donor_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
