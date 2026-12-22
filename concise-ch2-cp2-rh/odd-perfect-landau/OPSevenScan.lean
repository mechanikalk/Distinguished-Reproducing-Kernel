import OPSevenFactor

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

/-- Compare the same scan after multiplying by r−1.
    Removing rAi from (r−1)(p+1)v leaves the gap G. -/
theorem op_seven_scan (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (ha : rc_count Q e o a) (hp : CountPrime Q e o p)
    (pj : am_mul Q e o p j b) (pe : IntrinsicSum Q p e q)
    (hv : rc_count Q e o v) (qv : am_mul Q e o q v z) (az : CountDvd Q e o a z)
    (hl : rc_count Q e o l) (lb : am_mul Q e o l b x) (ra : am_mul Q e o r a y)
    (xe : IntrinsicSum Q x e y) (lv : am_mul Q e o l v n)
    (hi : rc_count Q e o i) (ji : am_mul Q e o j i v)
    (hg : rc_count Q e o g) (ig : IntrinsicSum Q i g n) : CountDvd Q e o a g := by
  have law := an_group w
  obtain ⟨m,hm,pv⟩ := cd_mul w hp.1 hv
  have bi := am_compose w pj ji pv
  have mv := ad_right w law pe pv am_one_left qv
  obtain ⟨j',_,lm⟩ := cd_mul w hl hm
  have hz := count_mul w (rc_succ hp.1 pe) hv qv
  obtain ⟨t',_,lz⟩ := cd_mul w hl hz
  obtain ⟨d',_,yi⟩ := cd_mul w (count_mul w hr.1 ha ra) hi
  have fi := ad_right w law xe (am_compose w lb bi lm) am_one_left yi
  have dg := bezout_translate w ig fi (ag_distrib w mv lm lv lz)
  have ad : CountDvd Q e o a d' :=
    cd_trans w ⟨r,hr.1,aq_comm w ra (cd_axis w ha)⟩ ⟨i,hi,yi⟩
  have at' := cd_trans w az ⟨l,hl,aq_comm w lz (cd_axis w hz)⟩
  exact cd_diff w ha hg ad at' dg

#print axioms op_seven_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
