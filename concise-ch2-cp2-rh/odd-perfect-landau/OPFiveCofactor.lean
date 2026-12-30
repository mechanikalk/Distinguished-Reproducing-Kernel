import OPLengthStep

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

/-- At odd prime length q, both factors of the excess over q
    are multiples of q. Removing q leaves one plus a multiple of q. -/
theorem op_length_cofactor (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (qd : ¬ CountDvd Q e o q d)
    (pe : CongruentCount Q e o q p e) (pow : rpow_at Q e o p k a)
    (power : DivisorRead Q e o a h b) (ke : IntrinsicSum Q k e q) :
    ∃ v, rc_count Q e o v ∧ am_mul Q e o q v b ∧ ¬ CountDvd Q e o q v := by
  obtain ⟨m,hm,me⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨i,hi,qi⟩ := residue_gap_dvd w hq.1 hm (an_swap w me) (residue_symm pe)
  obtain ⟨x,y,z,r,hx,mx,yq,dx,kr,zr⟩ := op_length_step w two hp hq pe hm me pow power ke
  have qz := residue_dvd_transport w hq.1 (residue_symm zr)
    ⟨k,rpow_count pow,aq_comm w kr (cd_axis w hq.1)⟩
  have qx := (count_euclid w hq (rc_succ (count_one w) two) hx dx qz).resolve_left qd
  obtain ⟨t,ht,ix⟩ := cd_mul w hi hx
  obtain ⟨u,qu,_⟩ := am_total w (cd_axis w hq.1) t
  have qt := am_move w qu am_refl am_refl (am_rev (am_assoc w qi ix mx qu))
  obtain ⟨v,te⟩ := (an_group w).reversible.toProbeSum.total t e
  obtain ⟨n,qv,_⟩ := am_total w (cd_axis w hq.1) v
  have nb := (an_group w).single (ag_distrib w te qt (am_one_right w (cd_axis w hq.1)) qv) yq
  refine ⟨v,rc_succ ht te,am_move w qv am_refl am_refl nb,?_⟩
  intro hit
  have div := cd_trans w qx (show CountDvd Q e o x t from ⟨i,hi,aq_comm w ix (cd_axis w hx)⟩)
  obtain ⟨g,hg,qg⟩ := cd_diff w hq.1 (count_one w) div hit te
  exact hq.2.2.1 (factor_one w hq.1 hg qg).1

/-- A scan through the fourth power in the unit class modulo five
    records exactly one factor of five. -/
theorem op_five_cofactor (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (pe : CongruentCount Q e o q p e) (pow : rpow_at Q e o p l a)
    (power : DivisorRead Q e o a h b) :
    ∃ v, rc_count Q e o v ∧ am_mul Q e o q v b ∧ ¬ CountDvd Q e o q v := by
  have hd := rc_succ (count_one w) two
  have dt := az_rotate w (az_rotate w three two four) three five
  have qd := fixed_small_nonmultiple w hq.1 hq.2.1 hd (roc_live w (count_one w) two)
    ⟨t,rc_succ hd three,roc_live w hd three,dt⟩
  exact op_length_cofactor w two hp hq qd pe pow power five

#print axioms op_length_cofactor
#print axioms op_five_cofactor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
