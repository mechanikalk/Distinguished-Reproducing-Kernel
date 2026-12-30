import OPLengthSix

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

/-- The scan at 3^6 reads one more than a positive double.
    Its residue is the length's residue, and its positive
    exponent rules out a unit reading. -/
theorem op_scale_witness (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) :
    ∃ i v j y g h, IntrinsicSum Q t t i ∧ rpow_at Q e o t i v ∧
      DivisorRead Q e o v j y ∧ rc_count Q e o g ∧ (¬ SameRow Q g o) ∧
      IntrinsicSum Q g g h ∧ IntrinsicSum Q h e y := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := count_prime_three w two three
  obtain ⟨i,hi,dt⟩ := cd_mul w hd ht.1
  have ni := aq_live w dt nd ht.2.1
  obtain ⟨v,_,pow,_⟩ := rpow_total w (cd_axis w ht.1) hi
  have tally := (multiplicity_power w ht pow t).1 am_refl
  obtain ⟨hv,nv⟩ := tally_input w tally
  obtain ⟨j,y,read,_⟩ := divisor_read_exists w hv nv
  obtain ⟨l,ie⟩ := (an_group w).reversible.toProbeSum.total i e
  have te := residue_symm (residue_add_multiple w one hd nd one
    (am_one_right w (cd_axis w hd)) (an_swap w three))
  have yl := op_power_residue w ht pow read hd nd te ie
  have el := residue_add_multiple w one hd nd ht.1 dt (an_swap w ie)
  obtain ⟨g,h,hg,dg,he⟩ := (count_class_quotient w hd nd one ⟨e,one,am_one_live w,two⟩).mp
    (residue_trans w hd yl (residue_symm el))
  refine ⟨i,v,j,y,g,h,(ri_double w two).mp dt,pow,read,hg,?_,(ri_double w two).mp dg,he⟩
  intro go
  have ho := (am_zero w dg).mpr (.inr go)
  have ye := am_rev ((rc_add_zero w ho).mp (an_swap w he))
  exact ni (tally_unit w tally (op_unit_read w read ye))

#print axioms op_scale_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
