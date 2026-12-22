import OPFocusBase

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


/-- The same power A supplies p, the remaining reading i has
    bounded part T away from r, and the pure divisor C of the
    remainder has at least H prime rows. -/
def OPFocus (Q : X → X → Prop) (e o d p m q v K J H : X) : Prop :=
  ∃ r k a h b n l i j x Y T C f' U y,
    CountPrime Q e o r ∧ CountDvd Q e o r m ∧ rpow_at Q e o r k a ∧
    DivisorRead Q e o a h b ∧ am_mul Q e o a n m ∧ (¬ CountDvd Q e o r n) ∧
    DivisorRead Q e o n l i ∧ rc_count Q e o j ∧ am_mul Q e o p j b ∧ Smaller Q e o j J ∧ am_mul Q e o j i v ∧
    (CountDvd Q e o r q → Within Q e o r K) ∧ rpow_at Q e o r x Y ∧
    rc_count Q e o T ∧ (¬ CountDvd Q e o r T) ∧ am_mul Q e o Y T i ∧ Smaller Q e o T J ∧
    CountDvd Q e o C n ∧ DivisorRead Q e o C f' U ∧ CountDvd Q e o U Y ∧
    rpow_at Q e o r y U ∧ OPFocusRows Q e o d r C H ∧
    ∃ F, am_mul Q e o K p F ∧ Within Q e o v F

/-- The bounded multiplier can account for at most J full
    powers before the remaining divisor sum becomes pure. -/
theorem op_focus_strip {K J U H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hK : rc_count Q e o K)
    (kd : am_mul Q e o K d J) (kp : am_mul Q e o K p U) (vk : Within Q e o v U)
    (hp : CountPrime Q e o p) (op' : ¬ CountDvd Q e o d p)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v) (pv : am_mul Q e o p v s)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (mm : IntrinsicSum Q m m z)
    (read : DivisorRead Q e o m c s) (odd : ¬ CountDvd Q e o d m)
    (ht : rc_count Q e o t) (te : IntrinsicSum Q t e H)
    (tj : IntrinsicSum Q t J g) (ge : IntrinsicSum Q g e u)
    (many : ¬ OPFew Q e o m u) : OPFocus Q e o d p m q v K J H := by
  obtain ⟨r,k,a,h,b,n,l,i,j,x,Y,T,hr,rm,or',pow,power,an',free,base,hj,pj,small,ji,
    limit,ry,hT,rt,yt,low⟩ := op_focus_donor w two hK kd kp vk hp op' hv ov pv pe qv mm read odd
  have hn := (count_read_counts w base.2).1
  have hd := rc_succ (count_one w) two
  have hJ := count_mul w hK hd kd
  have hg := count_add w ht hJ tj
  have wide : ¬ OPFew Q e o n g := fun few =>
    many (op_tail_restore w hr rm pow hn an' free base few hg ge)
  obtain ⟨D',_,dj,_⟩ := rpow_total w (cd_axis w hd) hJ
  obtain ⟨s',hs',ns',ts⟩ := low
  have bound := within_trans w (show Within Q e o T J from ⟨s',hs',ts⟩)
    (op_pow_covers w hd ⟨e,count_one w,am_one_live w,two⟩ dj)
  obtain ⟨C,f',W,y,cn,scan,wy,rw',large⟩ := op_pure_tail w two hr ry hT rt base yt dj bound ht tj wide
  have nm : CountDvd Q e o n m := ⟨a,(count_read_counts w power.2).1,aq_comm w an' (cd_axis w hn)⟩
  have oc := fun dc => odd (cd_trans w dc (cd_trans w cn nm))
  exact ⟨r,k,a,h,b,n,l,i,j,x,Y,T,C,f',W,y,hr,rm,pow,power,an',free,base,hj,pj,small,ji,limit,
    ry,hT,rt,yt,⟨s',hs',ns',ts⟩,cn,scan,wy,rw',op_focus_rows w two hr or' rw' scan oc ht te large,U,kp,vk⟩

#print axioms OPFocus
#print axioms op_focus_strip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
