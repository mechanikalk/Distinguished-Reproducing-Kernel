import OPFocusRead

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


/-- Select the full power supplying p. With z=2m and q=p+1,
    the other factor has a divisor reading of the form r^x T.
    The two non-power factors j and T are bounded together. -/
theorem op_focus_donor {K J U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hK : rc_count Q e o K)
    (kd : am_mul Q e o K d J) (kp : am_mul Q e o K p U) (vk : Within Q e o v U)
    (hp : CountPrime Q e o p) (op' : ¬ CountDvd Q e o d p)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v) (pv : am_mul Q e o p v s)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (mm : IntrinsicSum Q m m z)
    (read : DivisorRead Q e o m c s) (odd : ¬ CountDvd Q e o d m) :
    ∃ r k a h b n l i j x Y T, CountPrime Q e o r ∧ CountDvd Q e o r m ∧
      (¬ CountDvd Q e o d r) ∧ rpow_at Q e o r k a ∧ DivisorRead Q e o a h b ∧
      am_mul Q e o a n m ∧ (¬ CountDvd Q e o r n) ∧ DivisorRead Q e o n l i ∧
      rc_count Q e o j ∧ am_mul Q e o p j b ∧ Smaller Q e o j J ∧ am_mul Q e o j i v ∧
      (CountDvd Q e o r q → Within Q e o r K) ∧
      rpow_at Q e o r x Y ∧ rc_count Q e o T ∧ (¬ CountDvd Q e o r T) ∧
      am_mul Q e o Y T i ∧ Smaller Q e o T J := by
  obtain ⟨r,k',a',_,b',hr,rm,_,rt,rl,scan,pg⟩ := op_donor w read hp ⟨v,hv,pv⟩
  obtain ⟨k,a,n,h,b,l,i,rk,pow,an',free,power,base,_,bi⟩ := op_split_read w hr read
  have eq := rpow_congr w rl pow am_refl (tally_unique w (hit_weight w r) rt rk)
  have pb := cd_move w pg am_refl (divisor_read_unique w scan power eq).2
  have or' := fun dr => odd (cd_trans w dr rm)
  obtain ⟨j,x,Y,T,_,_,hj,pj,ji,_,_,small,_,ry,ht,_,yt,rt,_,tj,_,back⟩ :=
    op_focus_read w two hK kd kp vk hp op' hv ov pv pe qv mm hr or' pow power pb base an' bi
  exact ⟨r,k,a,h,b,n,l,i,j,x,Y,T,hr,rm,or',pow,power,an',free,base,hj,pj,small,ji,
    fun rq => (back rq).1,ry,ht,rt,yt,tj⟩

#print axioms op_focus_donor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
