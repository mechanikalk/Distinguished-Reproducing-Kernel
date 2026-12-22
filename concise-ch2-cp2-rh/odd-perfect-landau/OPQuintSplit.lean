import OPQuintExact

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

/-- The mixed base lies beyond five. Its fourth power
    removes no copy of five, and the fifth power returns at r. -/
theorem op_quint_split {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d) (rf : ¬ SameRow Q r F)
    (pow : rpow_at Q e o r k a) (fa : am_mul Q e o F a u)
    (base : DivisorRead Q e o m j u) (odd : ¬ CountDvd Q e o d m)
    (fm : CountDvd Q e o F m) :
    ∃ q y v i z h b n c s p, CountPrime Q e o q ∧ Within Q e o F q ∧
      CountDvd Q e o F v ∧ rpow_at Q e o q l y ∧ am_mul Q e o y v m ∧
      DivisorRead Q e o y i z ∧ rpow_at Q e o r h b ∧ am_mul Q e o F b z ∧
      CountDvd Q e o r z ∧ rc_count Q e o n ∧ am_mul Q e o n n v ∧
      DivisorRead Q e o v c s ∧ CountDvd Q e o s a ∧
      am_mul Q e o q y p ∧ CongruentCount Q e o r p e := by
  have one := count_one w
  have hd := rc_succ one two
  have hf := op_five_prime w two three four five
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w one two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have diff : ¬ SameRow Q r d := fun eq => rd (cd_move w (cd_self w hr.1) am_refl eq)
  have dr := op_distinct_free w hr pd diff
  have da : ¬ CountDvd Q e o d a := fun hit =>
    (multiplicity_support w pd ((multiplicity_power w hr pow d).2 diff)).mp hit am_refl
  have ou : ¬ CountDvd Q e o d u := fun du =>
    da ((count_euclid w pd hf.1 (op_period_power_count w hr.1 pow) fa du).resolve_left
      (fun df => odd (cd_trans w df fm)))
  obtain ⟨q,y,v,i,z,h,b,n,c,s,hq,_,qf,full,yv,scan,rh,fb,rz,hn,nn,read,sa⟩ :=
    op_five_split w two three four five hr dr rf pow fa base odd ou
  have hy := op_period_power_count w hq.1 full
  have no := (multiplicity_power w hq full F).2 qf
  have fv := (count_euclid w hf hy (count_read_counts w read.2).1 yv fm).resolve_left
    (fun fy => (multiplicity_support w hf no).mp fy am_refl)
  have q1 := (op_five_hit w two three four five hq hf full scan five
    ⟨d,hd,op_four w two three four⟩ ⟨b,op_period_power_count w hr.1 rh,fb⟩).1
  obtain ⟨l',hl,le⟩ := (rc_cases hq.1).resolve_left hq.2.1
  have nl : ¬ SameRow Q l' o := fun lo =>
    hq.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  have fl := divisor_within w hf.1 nl (residue_gap_dvd w hf.1 hl (an_swap w le) (residue_symm q1))
  obtain ⟨p,_,qy⟩ := cd_mul w hq.1 hy
  exact ⟨q,y,v,i,z,h,b,n,c,s,p,hq,within_trans w fl ⟨e,one,le⟩,fv,full,yv,scan,rh,fb,rz,
    hn,nn,read,sa,qy,(op_power_hit w hq hr full scan qy five).1.mpr (.inr rz)⟩

#print axioms op_quint_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
