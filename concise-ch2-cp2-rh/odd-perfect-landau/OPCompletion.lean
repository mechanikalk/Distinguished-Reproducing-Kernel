import OPRatioTest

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

/-- Reconstruct an entire missing power from the remaining scan.
    Its sum is eliminated using the gap. The reverse proof requires
    no divisibility test on the complete endpoint. -/
theorem op_completion (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (read : DivisorRead Q e o n c s) (mm : IntrinsicSum Q m m z)
    (free : ¬ CountDvd Q e o p z) :
    IntrinsicSum Q n n s ↔
      ∃ v g x, CountGCD Q e o z u v ∧ am_mul Q e o a v u ∧
        rc_count Q e o g ∧ IntrinsicSum Q u g z ∧ am_mul Q e o p g x ∧
        IntrinsicSum Q x v z := by
  have hm := (count_read_counts w base.2).1
  have hu := (count_read_counts w base.2).2.2
  have hz := count_add w hm hm mm
  have law := an_group w
  have fm : ¬ CountDvd Q e o p m := fun pm => free (cd_add w pm pm mm)
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨h,b,power,_,hb,_⟩ := divisor_read_exists w ha na
  obtain ⟨nb,bu⟩ := op_chain_product w hp pow fm am power base read
  obtain ⟨l,_,az⟩ := cd_mul w ha hz
  have nn := ag_distrib w mm am am az
  constructor
  · intro perfect
    have target := am_move w az am_refl am_refl (law.single nn perfect)
    obtain ⟨v,hv,av⟩ := op_power_cancel w hp pow hb hu nb bu ⟨z,hz,target⟩
    obtain ⟨r,_,br⟩ := cd_mul w hb hv
    have ra := am_compose w br (aq_comm w av (cd_axis w hv)) bu
    have rz := (am_cancel w na (aq_comm w ra (cd_axis w ha)) target).mpr am_refl
    have bv := am_move w br am_refl am_refl rz
    obtain ⟨g,hg,ug,x,pg,xv⟩ := op_ratio_gap w hp pow power hu hv av bv
    exact ⟨v,g,x,op_ratio_gcd w hp pow hz free hb hv bv av,av,hg,ug,pg,xv⟩
  rintro ⟨v,g,x,gcd,av,hg,ug,pg,xv⟩
  have bv := op_ratio_test w hp pow power hu gcd.1 av hg ug pg xv
  have bl := op_reassociate w bv (aq_comm w av (cd_axis w gcd.1)) (aq_comm w az (cd_axis w hz))
  exact (ag_rows w am_refl am_refl (am_congr w bl bu am_refl am_refl)).mp nn

#print axioms op_completion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
