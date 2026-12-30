import OPGrowthFive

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

/-- Isolate the full power contributing five. Its exponent is four.
    The rest is a square and its reading divides the removed power. -/
theorem op_five_split (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) (ne : ¬ SameRow Q p g)
    (pow : rpow_at Q e o p k a) (ga : am_mul Q e o g a u)
    (base : DivisorRead Q e o m j u) (om : ¬ CountDvd Q e o d m)
    (ou : ¬ CountDvd Q e o d u) :
    ∃ q r v i z h b y c s, CountPrime Q e o q ∧ (¬ CountDvd Q e o d q) ∧
      (¬ SameRow Q q g) ∧ rpow_at Q e o q l r ∧ am_mul Q e o r v m ∧
      DivisorRead Q e o r i z ∧ rpow_at Q e o p h b ∧ am_mul Q e o g b z ∧
      CountDvd Q e o p z ∧ rc_count Q e o y ∧ am_mul Q e o y y v ∧
      DivisorRead Q e o v c s ∧ CountDvd Q e o s a := by
  have hd := rc_succ (count_one w) two
  have hg := op_five_prime w two three four five
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  obtain ⟨q,l',g',n,w',hq,qm,qg,tl,pg,scan,tw⟩ := op_donor w base hg ⟨a,ha,ga⟩
  have oq : ¬ CountDvd Q e o d q := fun dq => om (cd_trans w dq qm)
  obtain ⟨k',r,v,i,z,c,s,tk,pr,rv,_,power,rest,_,zs⟩ := op_split_read w hq base
  have same := rpow_congr w pg pr am_refl (tally_unique w (hit_weight w q) tl tk)
  have gz := cd_move w tw am_refl (divisor_read_unique w scan power same).2
  have hs := (count_read_counts w rest.2).2.2
  have dk := (cd_decide w hd (rpow_count pr)).resolve_right
    (fun miss => ou (op_supplies w two base om hq tk miss))
  have kl := op_donor_five_dvd w two three four five hp odd ne hq pr power dk pow ga gz ⟨s,hs,zs⟩
  have fourth := rpow_move w pr am_refl kl am_refl
  have unit := (op_five_hit w two three four five hq hg pr power
    ((ag_rows w (am_rev kl) am_refl am_refl).mp five) dk gz).1
  obtain ⟨b,hb,gb⟩ := gz
  obtain ⟨a',_,bs⟩ := cd_mul w hb hs
  have eq := (am_cancel w hg.2.1 (op_reassociate w gb bs zs) ga).mpr am_refl
  have prod := am_move w bs am_refl am_refl eq
  obtain ⟨h,pb⟩ := op_local_factor w hp pow hb ⟨s,hs,prod⟩
  obtain ⟨hr,_,hz⟩ := count_read_counts w power.2
  have nh : ¬ SameRow Q h o := by
    intro ho
    have be := rpow_congr w pb (rpow_zero (cd_axis w hp.1)) am_refl ho
    have zg := am_congr w gb (am_one_right w (cd_axis w hg.1)) am_refl be
    obtain ⟨x,hx,xe⟩ := (rc_cases hq.1).resolve_left hq.2.1
    have nx : ¬ SameRow Q x o := fun xo => hq.2.2.1 (am_rev ((rc_add_zero w xo).mp (an_swap w xe)))
    have gx := residue_gap_dvd w hg.1 hx (an_swap w xe) (residue_symm unit)
    obtain ⟨i',_,qr⟩ := cd_mul w hq.1 hr
    obtain ⟨j',_,xz⟩ := cd_mul w hx hz
    have en := an_swap w (op_geometric w hq fourth power xe qr xz)
    exact hg.2.2.1 (op_donor_three_bound w hg hx nx gx (an_swap w xe)
      (rpow_succ fourth five qr) hg.2.1 xz en
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr zg⟩)
  have pz := cd_trans w ((multiplicity_support w hp
    ((multiplicity_power w hp pb p).1 am_refl)).mpr nh) ⟨g,hg.1,aq_comm w gb (cd_axis w hb)⟩
  have hv := (count_read_counts w rest.2).1
  have ov : ¬ CountDvd Q e o d v := fun dv => om (cd_trans w dv ⟨r,hr,aq_comm w rv (cd_axis w hv)⟩)
  have sa : CountDvd Q e o s a := ⟨b,hb,aq_comm w prod (cd_axis w hs)⟩
  have os : ¬ CountDvd Q e o d s := fun ds => ou (cd_trans w ds ⟨z,hz,aq_comm w zs (cd_axis w hs)⟩)
  obtain ⟨y,hy,yy⟩ := (op_square_read w two rest ov).mp os
  exact ⟨q,r,v,i,z,h,b,y,c,s,hq,oq,qg,fourth,rv,power,pb,gb,pz,hy,yy,rest,sa⟩

#print axioms op_five_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
