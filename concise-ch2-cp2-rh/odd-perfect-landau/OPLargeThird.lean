import OPLowValues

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

/-- A prime in the unit class modulo three reaches seven. Since
    thirteen is six plus seven, three times thirteen is at most
    six times seven, already below p(p + 1) + 1. -/
theorem op_large_third (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l r)
    (six : IntrinsicSum Q t t i) (twelve : IntrinsicSum Q i i j)
    (thirteen : IntrinsicSum Q j e m) (hp : CountPrime Q e o p)
    (pe : CongruentCount Q e o t p e) (xe : IntrinsicSum Q p e x)
    (xy : am_mul Q e o p x u) (ue : IntrinsicSum Q u e z)
    (hv : rc_count Q e o v) (tv : am_mul Q e o t v z) : Smaller Q e o m v := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hi := count_add w ht ht six
  have hm := rc_succ (count_add w hi hi twelve) thirteen
  have ir := bezout_translate w four six seven
  have hr := rc_succ hi ir
  have im := az_rotate w twelve ir thirteen
  have rp := op_at_least_seven w two three four seven hp pe
  have le : Within Q e o i r := ⟨e,count_one w,ir⟩
  have ip := within_trans w le rp
  have rx := within_trans w rp ⟨e,count_one w,xe⟩
  obtain ⟨a,_,ti⟩ := cd_mul w ht hi
  obtain ⟨b,_,tr⟩ := cd_mul w ht hr
  obtain ⟨c,_,tm⟩ := cd_mul w ht hm
  obtain ⟨g,_,prod⟩ := cd_mul w hi hr
  obtain ⟨h,_,pr⟩ := cd_mul w hp.1 hr
  have ab := ag_distrib w im ti tr tm
  have bb := ad_right w (an_group w) six tr tr prod
  have cg := (op_shift w (an_swap w ab) bb).mpr (op_within_mul w ht le ti tr)
  have gu := op_target_bound w hr ip prod pr (op_within_mul w hp.1 rx pr xy)
  apply (op_bound w hv hm).resolve_left
  intro vm
  exact read_no_back w ⟨e,count_one w,am_one_live w,ue⟩
    (within_trans w (op_within_mul w ht vm tv tm) (within_trans w cg gu))

#print axioms op_large_third
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
