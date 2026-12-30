import OPOctLengthRoot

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

/-- All four copies of three surviving in B reach its length L. -/
theorem op_oct_length_order {F N E L V R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (de : am_mul Q e o d N E)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (oa : ¬ CountDvd Q e o d a)
    (first : DivisorRead Q e o a h b) (base : DivisorRead Q e o m j u)
    (om : ¬ CountDvd Q e o d m) (free : ¬ CountDvd Q e o p m)
    (nb : am_mul Q e o N b m) (ea : am_mul Q e o E a u) (ke : IntrinsicSum Q k e L)
    (tn : am_mul Q e o t N V) (nn : am_mul Q e o N N R) :
    CountDvd Q e o R L ∧ Within Q e o F p ∧ CongruentCount Q e o t p e := by
  have ht := count_prime_three w two three
  have hN := count_mul w ht.1 ht.1 tt
  have hV := count_mul w ht.1 hN tn
  obtain ⟨pt,dk,ol⟩ := op_oct_start w two three tt hp odd pow first om free nb ke
  obtain ⟨s,r,y,c,v,hs,sr,miss,hy,yy,nr,rest,pair⟩ :=
    op_oct_back w two three four five tt de hp odd pow oa first base om free nb ea
  have hr := count_mul w hy hy yy
  have rm : CountDvd Q e o r m := ⟨s,hs.1,aq_comm w sr (cd_axis w hr)⟩
  have os : ¬ CountDvd Q e o d s := fun ds => om (cd_trans w ds ⟨r,hr,sr⟩)
  have sb := (count_euclid w hs hN (count_read_counts w first.2).2.2 nb ⟨r,hr,sr⟩).resolve_left
    (fun sn => miss (cd_trans w sn nr))
  have pick : SameRow Q s F ∨ IntrinsicSum Q s e E :=
    pair.elim (fun left => .inl left.1) (fun right => .inr right.1)
  have va : am_mul Q e o t a v ∨ SameRow Q v a :=
    pair.elim (fun left => .inl left.2) (fun right => .inr right.2)
  obtain ⟨pe,vy⟩ := op_oct_length_root w two three four five tt de hp pow first ke dk ol
    hs os pick sb hy yy nr rest va rm nb tn
  obtain ⟨z,_,vv⟩ := cd_mul w hV hV
  have zm := cd_trans w (op_pair_dvd w hV hy vy vy vv yy) rm
  have rb := op_unscale w (aq_live w tt ht.2.1 ht.2.1) (count_mul w hN hN nn)
    (aq_quad w tn tn tt nn vv) nb zm
  have tr := cd_trans w (show CountDvd Q e o t N from ⟨t,ht.1,tt⟩) nr
  have ot : ¬ CountDvd Q e o d t := fun dt => om (cd_trans w dt (cd_trans w tr rm))
  have sq := rpow_succ (rpow_one w (cd_axis w ht.1)) two tt
  have fourth := rpow_add w sq sq (az_rotate w three two four) nn
  exact ⟨op_power_length_order w two hp ht ot pe pow first ke fourth rb,
    (op_odd_prime_gap w two three (az_rotate w four two five) hp odd).2.resolve_left pt,pe⟩

theorem op_oct_length {F N E L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (de : am_mul Q e o d N E)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (oa : ¬ CountDvd Q e o d a)
    (first : DivisorRead Q e o a h b) (base : DivisorRead Q e o m j u)
    (om : ¬ CountDvd Q e o d m) (free : ¬ CountDvd Q e o p m)
    (nb : am_mul Q e o N b m) (ea : am_mul Q e o E a u)
    (ke : IntrinsicSum Q k e L) (gg : am_mul Q e o F F g) :
    Within Q e o g L ∧ Within Q e o F p ∧ CongruentCount Q e o t p e := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hN := count_mul w ht ht tt
  obtain ⟨V,hV,tn⟩ := cd_mul w ht hN
  obtain ⟨R,_,nn⟩ := cd_mul w hN hN
  obtain ⟨rl,fp,pe⟩ :=
    op_oct_length_order w two three four five tt de hp odd pow oa first base om free nb ea ke tn nn
  have vr : CountDvd Q e o V R := ⟨t,ht,aq_comm w (op_reassociate w tt tn nn) (cd_axis w hV)⟩
  have vl := divisor_within w hV (roc_live w (rpow_count pow) ke) (cd_trans w vr rl)
  exact ⟨within_trans w ⟨d,hd,op_nona_twenty_seven w two three four five gg tt tn⟩ vl,fp,pe⟩

#print axioms op_oct_length_order
#print axioms op_oct_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
