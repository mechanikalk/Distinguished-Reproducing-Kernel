import OPDonorThree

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

/-- At σ(m)=3p^k, the full power supplying three is a square of
    one prime. Split off this square. The remaining scan divides p^k. -/
theorem op_three_split (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) (ne : ¬ SameRow Q p t)
    (pow : rpow_at Q e o p k a) (ta : am_mul Q e o t a u)
    (base : DivisorRead Q e o m j u) (om : ¬ CountDvd Q e o d m)
    (ou : ¬ CountDvd Q e o d u) :
    ∃ q r v i x z h b y c s, CountPrime Q e o q ∧ (¬ CountDvd Q e o d q) ∧
      (¬ SameRow Q q t) ∧ am_mul Q e o q q r ∧ am_mul Q e o r v m ∧
      IntrinsicSum Q q e i ∧ am_mul Q e o q i x ∧ IntrinsicSum Q x e z ∧
      rpow_at Q e o p h b ∧ am_mul Q e o t b z ∧ CountDvd Q e o p z ∧
      rc_count Q e o y ∧ am_mul Q e o y y v ∧ DivisorRead Q e o v c s ∧ CountDvd Q e o s a := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  obtain ⟨q,l,g,n,w',hq,qm,qt,tl,pg,scan,tw⟩ := op_donor w base ht ⟨a,ha,ta⟩
  have oq : ¬ CountDvd Q e o d q := fun dq => om (cd_trans w dq qm)
  obtain ⟨l',r,v,h',z,c,s,tl',pr,rv,_,power,rest,_,zs⟩ := op_split_read w hq base
  have same := rpow_congr w pg pr am_refl (tally_unique w (hit_weight w q) tl tl')
  have tz := cd_move w tw am_refl (divisor_read_unique w scan power same).2
  have hs := (count_read_counts w rest.2).2.2
  have dl := (cd_decide w hd (rpow_count pr)).resolve_right
    (fun miss => ou (op_supplies w two base om hq tl' miss))
  have ld := op_donor_three_dvd w two three hp odd ne hq pr power dl pow ta tz ⟨s,hs,zs⟩
  have qq := (rpow_step w (rpow_one w (cd_axis w hq.1))
    ((ag_rows w am_refl am_refl (am_rev ld)).mp two)).mp pr
  obtain ⟨i,x,qi,qx,xe⟩ := op_square_terms w two hq pr power ld
  obtain ⟨b,hb,tb⟩ := tz
  obtain ⟨g',_,bs⟩ := cd_mul w hb hs
  have ga := (am_cancel w ht.2.1 (op_reassociate w tb bs zs) ta).mpr am_refl
  have prod := am_move w bs am_refl am_refl ga
  obtain ⟨h,pb⟩ := op_local_factor w hp pow hb ⟨s,hs,prod⟩
  have nh : ¬ SameRow Q h o := by
    intro ho
    have be := rpow_congr w pb (rpow_zero (cd_axis w hp.1)) am_refl ho
    have zt := am_congr w tb (am_one_right w (cd_axis w ht.1)) am_refl be
    have qd := am_move w qx am_refl am_refl (rc_injective w xe three zt)
    have ie := (factor_two w hq.1 (rc_succ hq.1 qi) two qd).resolve_left hq.2.2.1
    exact hq.2.1 (rc_injective w qi ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ie)
  have pz := cd_trans w ((multiplicity_support w hp
    ((multiplicity_power w hp pb p).1 am_refl)).mpr nh) ⟨t,ht.1,aq_comm w tb (cd_axis w hb)⟩
  have hv := (count_read_counts w rest.2).1
  have ov : ¬ CountDvd Q e o d v := fun dv => om (cd_trans w dv
    ⟨r,(count_read_counts w power.2).1,aq_comm w rv (cd_axis w hv)⟩)
  have sa : CountDvd Q e o s a := ⟨b,hb,aq_comm w prod (cd_axis w hs)⟩
  have os : ¬ CountDvd Q e o d s := fun ds => ou
    (cd_trans w ds ⟨z,(count_read_counts w power.2).2.2,aq_comm w zs (cd_axis w hs)⟩)
  obtain ⟨y,hy,yy⟩ := (op_square_read w two rest ov).mp os
  exact ⟨q,r,v,i,x,z,h,b,y,c,s,hq,oq,qt,qq,rv,qi,qx,xe,pb,tb,pz,hy,yy,rest,sa⟩

#print axioms op_three_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
