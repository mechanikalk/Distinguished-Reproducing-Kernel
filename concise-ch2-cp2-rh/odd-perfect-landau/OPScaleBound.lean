import OPScaleReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Whenever v ≤ Kp, the complementary factor j in the donor reading
    pj is below K(K+1). A donor prime returning at p+1 is at most K+1.
    For j+1=rh the strict comparison pj < rv implies h ≤ K.
    Either r divides h+1 or cancelling the gap already gives j < 2K. -/
theorem op_scale_bound {K H J U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hK : rc_count Q e o K)
    (ke : IntrinsicSum Q K e H) (kk : am_mul Q e o K H J)
    (kp : am_mul Q e o K p U) (vk : Within Q e o v U)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v) (div : CountDvd Q e o j v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (az : CountDvd Q e o a z) :
    Smaller Q e o j J ∧ (CountDvd Q e o r q → Within Q e o r H) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have hJ := count_mul w hK (rc_succ hK ke) kk
  have nv : ¬ SameRow Q v o := fun vo => ov (cd_zero w hd vo)
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨D',_,kd⟩ := cd_mul w hK hd
  have twice := op_scale_twice (y := D') w two hK kp vk hr pow power hp hj pj hv
  rcases cd_decide w hr.1 (rc_succ hp.1 pe) with rq|miss
  · obtain ⟨i,hi,ji⟩ := div
    obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
    obtain ⟨x,_,lb⟩ := cd_mul w hl hb
    obtain ⟨y,_,ra⟩ := cd_mul w hr.1 ha
    have xe := op_geometric w hr pow power le ra lb
    obtain ⟨m,je⟩ := plus j e
    obtain ⟨u,rr⟩ := plus r r
    obtain ⟨n,_,lv⟩ := cd_mul w hl hv
    obtain ⟨⟨s,hs,rs⟩,um,g,_,ng,ig,ag⟩ :=
      op_scale_return w two hr odd ha hb hp hj pj hv ov hi ji pe qv az rq hl le lb ra xe je rr lv
    have an := within_trans w (divisor_within w ha ng ag) ⟨i,hi,an_swap w ig⟩
    obtain ⟨v',_,rv⟩ := cd_mul w hr.1 hv
    obtain ⟨R,_,kr⟩ := cd_mul w hK hr.1
    have jr := op_scale_product w hK kp vk hp hj pj hr.1 rv kr
      (op_scale_slope w hr hl hb hv lb ra xe lv an rv)
    obtain ⟨t,se⟩ := plus s e
    have low : Within Q e o r H := by
      rcases cd_decide w hr.1 (rc_succ hs se) with rt|rt
      · have sk := op_limit_cancel w hr.1 hr.2.1 hs hK rs (aq_comm w kr (cd_axis w hr.1))
          (op_many_succ w jr je)
        exact within_trans w (divisor_within w hr.1 (roc_live w hs se) rt)
          ((op_shift w (an_swap w se) (an_swap w ke)).mpr sk)
      have dr := op_twice w one hr.2.1 ⟨r,hr.1,am_one_left⟩ hr.2.2.1 two
      obtain ⟨c,_,ds⟩ := cd_mul w hd hs
      have cm := op_within_mul w hs dr (aq_comm w ds (cd_axis w hs)) (aq_comm w rs (cd_axis w hs))
      have ns : ¬ SameRow Q s o := fun so => roc_live w hj je ((am_zero w rs).mpr (.inr so))
      have sj := op_scale_trim w hs ns je ((ri_double w two).mp ds) cm
      have rj := op_scale_trim w hr.1 hr.2.1 je rr um
      have av := op_scale_factor w hr pow le hj hi ji hv nv lv ig ag hs je rs se rt sj rj
      have rk := op_limit_cancel w hd (roc_live w one two) hr.1 hK ((ri_double w two).mpr rr)
        (aq_comm w kd (cd_axis w hd)) (within_trans w um (op_many_succ w (twice av kd) je))
      exact within_trans w rk ⟨e,one,ke⟩
    exact ⟨(op_bound w hJ hj).resolve_left (fun u => read_no_back w jr
      (within_trans w (op_within_mul w hK low kr kk) u)),fun _ => low⟩
  have av := divisor_within w ha nv (op_power_cancel w hr pow (rc_succ hp.1 pe) hv miss qv az)
  have nK : ¬ SameRow Q K o := by
    intro ko
    obtain ⟨x,hx,vx⟩ := vk
    exact nv (ro_proper w (roc_nonnegative w hv) (roc_nonnegative w hx)
      ((ag_rows w am_refl am_refl ((am_zero w kp).mpr (.inl ko))).mp vx)).1
  obtain ⟨i,hi,ie⟩ := (rc_cases hK).resolve_left nK
  have dh := (op_shift w two (an_swap w ke)).mpr (show Within Q e o e K from ⟨i,hi,an_swap w ie⟩)
  exact ⟨(op_bound w hJ hj).resolve_left (fun u => read_no_back w (twice av kd)
    (within_trans w (op_within_mul w hK dh kd kk) u)),fun hit => (miss hit).elim⟩

#print axioms op_scale_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
