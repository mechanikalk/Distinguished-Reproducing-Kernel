import OPScaleTight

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


/-- Strip all copies of r from the complementary reading i in v=ji.
    The actual remaining factor T is below 2K and, if r divides p+1,
    below K. The product AT divides v or the same positive gap,
    according to which return occurs. -/
theorem op_scale_remainder {K J U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hK : rc_count Q e o K)
    (kd : am_mul Q e o K d J) (kp : am_mul Q e o K p U) (vk : Within Q e o v U)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v)
    (hi : rc_count Q e o i) (ji : am_mul Q e o j i v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (az : CountDvd Q e o a z) :
    ∃ x Y T C, CountMultiplicity Q e o r i x ∧ rpow_at Q e o r x Y ∧
      rc_count Q e o T ∧ (¬ SameRow Q T o) ∧ am_mul Q e o Y T i ∧
      (¬ CountDvd Q e o r T) ∧ am_mul Q e o a T C ∧ Smaller Q e o T J ∧
      ((¬ CountDvd Q e o r q) → CountDvd Q e o C v) ∧
      (CountDvd Q e o r q → Smaller Q e o T K ∧ ∃ l n g, rc_count Q e o l ∧
        IntrinsicSum Q l e r ∧ am_mul Q e o l v n ∧ IntrinsicSum Q i g n ∧
        (¬ SameRow Q g o) ∧ CountDvd Q e o C g) := by
  have one := count_one w
  have hd := rc_succ one two
  have nv : ¬ SameRow Q v o := fun vo => ov (cd_zero w hd vo)
  have ni : ¬ SameRow Q i o := fun io => nv ((am_zero w ji).mpr (.inr io))
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨f',Y,T,tx,ry,ht,nt,yt,rt⟩ := op_strip w hr hi ni
  obtain ⟨C,_,at'⟩ := cd_mul w ha ht
  have pair := fun z => op_scale_pair (z := z) w hr pow ht rt at'
  have ti : CountDvd Q e o T i :=
    ⟨Y,op_period_power_count w hr.1 ry,aq_comm w yt (cd_axis w ht)⟩
  have tv := cd_trans w ti ⟨j,hj,aq_comm w ji (cd_axis w hi)⟩
  have free : (¬ CountDvd Q e o r q) → CountDvd Q e o C v := fun miss =>
    pair v (op_power_cancel w hr pow (rc_succ hp.1 pe) hv miss qv az) tv
  rcases cd_decide w hr.1 (rc_succ hp.1 pe) with rq|miss
  · obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
    obtain ⟨x,_,lb⟩ := cd_mul w hl hb
    obtain ⟨y,_,ra⟩ := cd_mul w hr.1 ha
    have xe := op_geometric w hr pow power le ra lb
    obtain ⟨m,je⟩ := (an_group w).reversible.toProbeSum.total j e
    obtain ⟨u,rr⟩ := (an_group w).reversible.toProbeSum.total r r
    obtain ⟨n,_,lv⟩ := cd_mul w hl hv
    obtain ⟨_,um,g,hg,ng,ig,ag⟩ :=
      op_scale_return w two hr odd ha hb hp hj pj hv ov hi ji pe qv az rq hl le lb ra xe je rr lv
    have rj := op_scale_trim w hr.1 hr.2.1 je rr um
    have tg := cd_diff w ht hg ti (cd_trans w tv ⟨l,hl,aq_comm w lv (cd_axis w hv)⟩) ig
    have cg := pair g ag tg
    have tk := op_scale_tight w hK kp vk hr ha hp pj rj hl lb ra xe lv hi ni ig ng ht at' cg
    have kj : Within Q e o K J :=
      ⟨K,hK,(ri_double w two).mp (aq_comm w kd (cd_axis w hd))⟩
    have tj := (op_bound w (count_mul w hK hd kd) ht).resolve_left
      fun jt => read_no_back w tk (within_trans w kj jt)
    exact ⟨f',Y,T,C,tx,ry,ht,nt,yt,rt,at',tj,free,fun _ => ⟨tk,l,n,g,hl,le,lv,ig,ng,cg⟩⟩
  have tj := op_scale_free w two hK kd kp vk hr pow power hp hj pj hv nv ht at' (free miss)
  exact ⟨f',Y,T,C,tx,ry,ht,nt,yt,rt,at',tj,free,fun hit => (miss hit).elim⟩

#print axioms op_scale_remainder
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
