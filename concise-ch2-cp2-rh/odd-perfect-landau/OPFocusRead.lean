import OPPureTail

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


/-- Compare all full powers that can supply p, using the same
    multiplier v and the same cubic allowance. In the complement
    of any one such power, the part of the sum away from r is
    less than J. -/
theorem op_focus_read {K J U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hK : rc_count Q e o K)
    (kd : am_mul Q e o K d J) (kp : am_mul Q e o K p U) (vk : Within Q e o v U)
    (hp : CountPrime Q e o p) (op' : ¬ CountDvd Q e o d p)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v) (pv : am_mul Q e o p v s)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (mm : IntrinsicSum Q m m z)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (pb : CountDvd Q e o p b) (base : DivisorRead Q e o n c i)
    (an' : am_mul Q e o a n m) (bi : am_mul Q e o b i s) :
    ∃ j x Y T C D', rc_count Q e o j ∧ am_mul Q e o p j b ∧ am_mul Q e o j i v ∧
      am_mul Q e o d v D' ∧ Smaller Q e o b D' ∧ Smaller Q e o j J ∧
      CountMultiplicity Q e o r i x ∧ rpow_at Q e o r x Y ∧
      rc_count Q e o T ∧ (¬ SameRow Q T o) ∧ am_mul Q e o Y T i ∧
      (¬ CountDvd Q e o r T) ∧ am_mul Q e o a T C ∧ Smaller Q e o T J ∧
      ((¬ CountDvd Q e o r q) → CountDvd Q e o C v) ∧
      (CountDvd Q e o r q → Within Q e o r K ∧ Smaller Q e o T K ∧
        ∃ l f' g, rc_count Q e o l ∧ IntrinsicSum Q l e r ∧ am_mul Q e o l v f' ∧
          IntrinsicSum Q i g f' ∧ (¬ SameRow Q g o) ∧ CountDvd Q e o C g) := by
  obtain ⟨j,hj,pj⟩ := pb
  obtain ⟨hn,_,hi⟩ := count_read_counts w base.2
  obtain ⟨l,_,jl⟩ := cd_mul w hj hi
  have ji := am_move w jl am_refl am_refl
    ((am_cancel w hp.2.1 (op_reassociate w pj jl bi) pv).mpr am_refl)
  have div : CountDvd Q e o j v := ⟨i,hi,ji⟩
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  have ob : ¬ CountDvd Q e o d b := fun db =>
    ov (cd_trans w ((count_euclid w pd hp.1 hj pj db).resolve_left op') div)
  have am : CountDvd Q e o a m := ⟨n,hn,an'⟩
  have az := cd_add w am am mm
  obtain ⟨D',_,dv⟩ := cd_mul w hd hv
  obtain ⟨bd,jJ,limit⟩ :=
    op_scale_linear w two hK kd kp vk hr odd pow power ob hp hj pj hv ov div pe qv az dv
  obtain ⟨x,Y,T,C,tx,ry,ht,nt,yt,rt,at',tj,free,back⟩ :=
    op_scale_remainder w two hK kd kp vk hr odd pow power hp hj pj hv ov hi ji pe qv az
  exact ⟨j,x,Y,T,C,D',hj,pj,ji,dv,bd,jJ,tx,ry,ht,nt,yt,rt,at',tj,free,
    fun rq => ⟨limit rq,back rq⟩⟩

#print axioms op_focus_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
