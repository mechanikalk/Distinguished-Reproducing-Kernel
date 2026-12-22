import OPSeptGrowth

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

/-- Separate the power supplying a prime multiplier from the
    square left over. Its own base cannot be that multiplier. -/
theorem op_sept_split {S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hS : CountPrime Q e o S)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (base : DivisorRead Q e o m j u) (om : ¬ CountDvd Q e o d m)
    (ou : ¬ CountDvd Q e o d u) (sa : am_mul Q e o S a u)
    (sm : CountDvd Q e o S m) (hy : rc_count Q e o y) (yy : am_mul Q e o y y m) :
    ∃ q l r v i z c s b x, CountPrime Q e o q ∧ rpow_at Q e o q l r ∧
      am_mul Q e o r v m ∧ DivisorRead Q e o r i z ∧ DivisorRead Q e o v c s ∧
      am_mul Q e o z s u ∧ CountDvd Q e o s a ∧ CountDvd Q e o S v ∧
      rc_count Q e o b ∧ am_mul Q e o b b v ∧ am_mul Q e o q q x ∧ Within Q e o x r := by
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  obtain ⟨q,l',g',n,w',hq,qm,qS,tl,pg,scan,tw⟩ := op_donor w base hS ⟨a,ha,sa⟩
  obtain ⟨l,r,v,i,z,c,s,tk,pr,rv,free,power,rest,_,zs⟩ := op_split_read w hq base
  have same := rpow_congr w pg pr am_refl (tally_unique w (hit_weight w q) tl tk)
  obtain ⟨g,hg,sg⟩ := cd_move w tw am_refl (divisor_read_unique w scan power same).2
  obtain ⟨hv,_,hs⟩ := count_read_counts w rest.2
  obtain ⟨a',_,gs⟩ := cd_mul w hg hs
  have eq := (am_cancel w hS.2.1 (op_reassociate w sg gs zs) sa).mpr am_refl
  have prod := am_move w gs am_refl am_refl eq
  obtain ⟨hr,_,hz⟩ := count_read_counts w power.2
  have ov : ¬ CountDvd Q e o d v := fun dv => om (cd_trans w dv ⟨r,hr,aq_comm w rv (cd_axis w hv)⟩)
  have os : ¬ CountDvd Q e o d s := fun ds => ou (cd_trans w ds ⟨z,hz,aq_comm w zs (cd_axis w hs)⟩)
  obtain ⟨b,hb,bb⟩ := (op_square_read w two rest ov).mp os
  have sv := (op_base_hits w hq pr hv free rv hS.1).mp
    ⟨sm,op_distinct_free w hS hq (fun eq => qS (am_rev eq))⟩
  obtain ⟨x,hx,qq⟩ := cd_mul w hq.1 hq.1
  obtain ⟨b',hb',qb,qb'⟩ := op_square_power_pair w hy yy hq qm tk pr
  have xr := op_pair_dvd w hq.1 hb' (cd_self w hq.1) qb' qq qb
  exact ⟨q,l,r,v,i,z,c,s,b,x,hq,pr,rv,power,rest,zs,⟨g,hg,aq_comm w prod (cd_axis w hs)⟩,
    sv,hb,bb,qq,divisor_within w hx power.1 xr⟩

#print axioms op_sept_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
