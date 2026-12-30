import OPShiftFixedTerm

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

/-- At a prime dividing the stride, each norm contributes at most
    the prime powers in g. Multiply these comparisons over the scan. -/
theorem op_shift_fixed {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (ha : rc_count Q e o a) (aa : am_mul Q e o a a s) (ae : IntrinsicSum Q s e b)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g F)
    (bb : am_mul Q e o b b t) (hg' : CountDvd Q e o t g)
    (hp : CountPrime Q e o p) (pf : CountDvd Q e o p F)
    (prod : OPBatch Q e o F a k u) (pg : rpow_at Q e o g k z) :
    OPPrimePart Q e o p u z := by
  have hd := rc_succ (count_one w) two
  have hf := count_mul w hd hg dg
  have gf : CountDvd Q e o g F := ⟨d,hd,aq_comm w dg (cd_axis w hg)⟩
  refine op_batch_induct prod (fun i v => ∀ z, rpow_at Q e o g i z →
    OPPrimePart Q e o p v z) ?_ ?_ z pg
  · intro i v io ve z gi
    have ze := (rpow_zero_iff w (cd_axis w hg) io).mp gi
    exact op_part_dvd w (cd_move w (cd_self w (count_one w)) (am_rev ve) (am_rev ze))
  intro i j h x c n v y old ih ij fj ah xx ce nv z gj
  obtain ⟨hi,hv,live⟩ := op_batch_live w hf ha old
  have hj := rc_succ hi ij
  have fh : CountDvd Q e o F h := ⟨j,hj,fj⟩
  have term := op_shift_fixed_term w ha aa ae ng bb hg' hp
    (cd_trans w pf fh) (cd_trans w gf fh) ah xx ce
  have hx := count_add w ha (count_mul w hf hj fj) ah
  have hc := count_mul w hx hx xx
  obtain ⟨l,_,gi,_⟩ := rpow_total w (cd_axis w hg) hi
  exact op_part_mul w hp (rc_succ hc ce) (roc_live w hc ce) hv live
    (op_period_power_count w hg gi) term (ih l gi) nv ((rpow_step w gi ij).mp gj)

#print axioms op_shift_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
