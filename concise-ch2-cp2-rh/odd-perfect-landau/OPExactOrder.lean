import OPExactLength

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

/-- The prime reading forces the chain length to divide its predecessor.
    Otherwise the two returns put the base in the unit class, though its
    positive predecessor is smaller than the reading. -/
theorem op_exact_order (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j y)
    (power : DivisorRead Q e o y h b) (hr : CountPrime Q e o r)
    (br : SameRow Q b r) (je : IntrinsicSum Q j e s)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r) : CountDvd Q e o s l := by
  have hs := op_exact_length w hq full power hr br je
  refine (cd_decide w hs.1 hl).resolve_right ?_
  intro miss
  have cop := op_image_coprime w hs.1 ((count_image_prime w hs.1 hs.2.1).mp hs) miss
  have rb := cd_move w (cd_self w hr.1) am_refl (am_rev br)
  have hy := (count_read_counts w power.2).1
  obtain ⟨z,_,qy⟩ := cd_mul w hq.1 hy
  have ze := (op_power_hit w hq hr full power qy je).1.mpr (.inr rb)
  have rq : ¬ CountDvd Q e o r q := by
    intro div
    have rz := cd_trans w div (show CountDvd Q e o q z from ⟨y,hy,qy⟩)
    obtain ⟨a,ha,ra⟩ := residue_dvd_transport w hr.1 ze rz
    exact hr.2.2.1 (factor_one w hr.1 ha ra).1
  obtain ⟨x,_,ql,_⟩ := rpow_total w (cd_axis w hq.1) hl
  have xe := op_prime_return w hr le hq.1 rq ql
  have qe := op_period_consecutive w hr hq.1 ql (rpow_succ full je qy) xe ze cop
  obtain ⟨t,ht,te⟩ := (rc_cases hq.1).resolve_left hq.2.1
  have nt : ¬ SameRow Q t o := fun h => hq.2.2.1 (am_rev ((rc_add_zero w h).mp (an_swap w te)))
  have rt := residue_gap_dvd w hr.1 ht (an_swap w te) (residue_symm qe)
  have nj : ¬ SameRow Q j o := fun h => hs.2.2.1 (am_rev ((rc_add_zero w h).mp (an_swap w je)))
  have div := (multiplicity_support w hq ((multiplicity_power w hq full q).1 am_refl)).mpr nj
  obtain ⟨a,i,u,v,old,_,uq,vb⟩ := op_before w power.2 hq.1 hq.2.1
    (fun _ qa => cd_move w div qa am_refl) (divisor_within w hq.1 power.1 div)
  have qv : Within Q e o q v := ⟨u,(count_read_counts w old).2.2,an_swap w uq⟩
  obtain ⟨d,hd,qd⟩ := within_trans w qv vb
  have qr : Within Q e o q r := ⟨d,hd,(ag_rows w am_refl am_refl br).mp qd⟩
  exact read_no_back w ⟨e,count_one w,am_one_live w,te⟩
    (within_trans w qr (divisor_within w hr.1 nt rt))

#print axioms op_exact_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
