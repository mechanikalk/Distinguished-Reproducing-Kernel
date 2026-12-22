import OPScalePair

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


/-- In the returning case r ≤ j gives (r−1)p ≤ A.
    A positive gap containing AT then gives AT ≤ G < (r−1)v ≤ KA. -/
theorem op_scale_tight {K U : X} (w : rw_marked Q e o f M D P)
    (hK : rc_count Q e o K) (kp : am_mul Q e o K p U) (vk : Within Q e o v U)
    (hr : CountPrime Q e o r) (ha : rc_count Q e o a)
    (hp : CountPrime Q e o p) (pj : am_mul Q e o p j b) (rj : Within Q e o r j)
    (hl : rc_count Q e o l) (lb : am_mul Q e o l b x) (ra : am_mul Q e o r a y)
    (xe : IntrinsicSum Q x e y) (lv : am_mul Q e o l v n)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (ig : IntrinsicSum Q i g n) (ng : ¬ SameRow Q g o)
    (ht : rc_count Q e o t) (at' : am_mul Q e o a t c)
    (cg : CountDvd Q e o c g) : Smaller Q e o t K := by
  obtain ⟨s,hs,lp⟩ := cd_mul w hl hp.1
  obtain ⟨z,_,sr⟩ := cd_mul w hs hr.1
  have sa := op_limit_cancel w hr.1 hr.2.1 hs ha (aq_comm w sr (cd_axis w hr.1)) ra
    (within_trans w (op_within_mul w hs rj sr (am_compose w lp pj lb)) ⟨e,count_one w,xe⟩)
  obtain ⟨m,_,ka⟩ := cd_mul w hK ha
  obtain ⟨u,_,lu⟩ := cd_mul w hl (count_mul w hK hp.1 kp)
  obtain ⟨v',_,lk⟩ := cd_mul w hl hK
  have ks := op_reassociate w (aq_comm w lk (cd_axis w hK)) lp (am_compose w lk kp lu)
  have nm := within_trans w (op_within_mul w hl vk lv lu) (op_within_mul w hK sa ks ka)
  refine (op_bound w hK ht).resolve_left fun kt => read_no_back w ⟨i,hi,ni,an_swap w ig⟩ ?_
  exact within_trans w nm (within_trans w (op_within_mul w ha kt (aq_comm w ka (cd_axis w ha)) at')
    (divisor_within w (count_mul w ha ht at') ng cg))

#print axioms op_scale_tight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
