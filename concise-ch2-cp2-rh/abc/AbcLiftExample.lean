import AbcLiftSeven
import AbcLiftFortyNine
import AbcLiftExampleBase
import AbcLiftUniform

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

/-- 3+8=11. At degree three the quotient is 7², the new radical
    factor and the excess are both 7, and the estimate applies at 2. -/
def AbcLiftExample (Q : X → X → Prop) (e o h l F : X) : Prop :=
  ∃ m p b c n r x y z N s q R u g A B v V j H, IntrinsicSum Q l l m ∧
    IntrinsicSum Q m e p ∧ IntrinsicSum Q p e b ∧ CountPrime Q e o p ∧
    AbcPoint Q e o l b c n r ∧ AbcRaisedData Q e o l b c r h l x y z N s q R u g A B v V ∧
    am_mul Q e o p p q ∧ SameRow Q u p ∧ SameRow Q g p ∧ AbcLiftExcess Q e o g l p ∧
    Within Q e o p r ∧ am_mul Q e o F l j ∧ rpow_at Q e o j l H ∧ AbcEstimate Q e o z s h H

theorem abc_lift_example (w : rw_marked Q e o f M D P) {F : X}
    (two : IntrinsicSum Q e e h) (three : IntrinsicSum Q h e l) (four : am_mul Q e o h h F) :
    AbcLiftExample Q e o h l F := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,six⟩ := plus l l
  obtain ⟨p,seven⟩ := plus m e
  obtain ⟨b,eight⟩ := plus p e
  have hp := abc_lift_seven w two three six seven
  obtain ⟨c,n,r,point,pr,pc,pl⟩ := abc_lift_example_base w two three six seven eight hp
  obtain ⟨x,y,z,N,s,q,R,u,g,A,B,v,V,data⟩ := abc_raised_data w point (count_one w) two three
  have pp := abc_lift_forty_nine w two three six seven eight point data
  have keep := data
  obtain ⟨_,_,_,_,_,_,_,hu,_,hg,ug,_⟩ := keep
  obtain ⟨fresh,single⟩ := abc_lift_new w point data hp
  have pu := fresh.mpr ⟨⟨p,hp.1,pp⟩,pc⟩
  have ht := single pu
  have ne : ¬ SameRow Q u e := fun ue => am_one_live w (tally_unit w ht ue)
  have ng : ¬ SameRow Q g e := by
    intro ge
    have uq := am_congr w (am_one_right w (cd_axis w hu)) ug am_refl (am_rev ge)
    have pq := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
    have ph := (multiplicity_power w hp pq p).1 am_refl
    exact (abc_leg_two_prime w two).2.2.1
      (tally_unique w (hit_weight w p) ph (tally_move w ht uq am_refl))
  obtain ⟨up,gp⟩ := count_prime_square_pair w hp hu hg ne ng ug pp
  have ex : AbcLiftExcess Q e o g l p := by
    refine ⟨hp.1,?_⟩
    intro i t hi li
    constructor
    · intro gt
      exact (count_euclid w hp point.1 hi li (cd_move w gt gp am_refl)).resolve_left pl
    exact fun pi' => cd_move w (cd_trans w pi' ⟨l,point.1,aq_comm w li (cd_axis w hi)⟩)
      (am_rev gp) am_refl
  have hh := rc_succ (count_one w) two
  obtain ⟨j,K,I,H,fl,jK,eI,KI,_,_,bound⟩ :=
    abc_lift_uniform w two four hh three (count_one w) (am_one_live w)
  have hj := count_mul w (count_mul w hh hh four) point.1 fl
  have jH := (rpow_product w (am_one_right w (cd_axis w hj)) jK eI).mpr KI
  exact ⟨m,p,b,c,n,r,x,y,z,N,s,q,R,u,g,A,B,v,V,j,H,six,seven,eight,hp,point,data,
    pp,up,gp,ex,pr,fl,jH,abc_lift_allow w (count_one w) bound point hh three data
      (abc_within_self w l) ex am_one_left pr⟩

#print axioms AbcLiftExample
#print axioms abc_lift_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
