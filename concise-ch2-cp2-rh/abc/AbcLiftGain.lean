import AbcLiftChain
import AbcLiftCount
import AbcLiftOrder
import AbcLiftNew
import AbcLiftSize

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

variable {A B R V : X}

/-- Missing every new prime would force q to divide d by the
    simultaneous comparison at all the old primes. -/
theorem abc_lift_gain (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (two : IntrinsicSum Q e e h) (three : IntrinsicSum Q h e l)
    (big : Smaller Q e o l c)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (ii : IntrinsicSum Q i i t) (td : IntrinsicSum Q t e d)
    (data : AbcRaisedData Q e o a b c r t d x y z m s q R u g A B v V) :
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p u ∧
      CountDvd Q e o p q ∧ ¬ CountDvd Q e o p c := by
  have keep := data
  obtain ⟨ad,bd,out,hq,nq,cq,_,hu,_,_,ug,_⟩ := keep
  have xy := out.2.2.2.2.2.1
  have hd := rpow_count ad
  have nd := roc_live w (count_add w hi hi ii) td
  have odd := (abc_lift_parity w two hd).mpr ⟨i,t,hi,ii,td⟩
  have nu := fun uo => nq ((am_zero w ug).mpr (.inl uo))
  have ne : ¬ SameRow Q u e := by
    intro ue
    have dq := abc_lift_size w point two three big hi ni ii td ad bd xy hq cq
    refine read_no_back w dq (divisor_within w hq nd
      ((multiplicity_order w hq nq hd nd).mpr ?_))
    intro p j k hp qj dk
    rcases hs_row_cases w j o with jo|nj
    · exact ⟨k,tally_output w (hit_weight w p) dk,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩
    have pq := (multiplicity_support w hp qj).mpr nj
    have pc : CountDvd Q e o p c := by
      refine (cd_decide w hp.1 (abc_positive w point).1).resolve_right ?_
      intro miss
      obtain ⟨b',hb',pb⟩ := (abc_lift_new w point data hp).1.mpr ⟨pq,miss⟩
      exact hp.2.2.1 (factor_one w hp.1 hb' (am_move w pb am_refl am_refl ue)).1
    obtain ⟨I,dI,qI⟩ := abc_lift_count w point two hd nd odd ad bd xy cq hp pc
    have jk := am_trans (tally_unique w (hit_weight w p) qj qI) (tally_unique w (hit_weight w p) dI dk)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr jk⟩
  obtain ⟨p,hp,pu⟩ := count_prime_factor w hu nu ne
  exact ⟨p,hp,pu,(abc_lift_new w point data hp).1.mp pu⟩

/-- At prime degree d a new prime exceeds 2d. Its one copy in u
    gives the growth step independently of the multiplicity in q. -/
theorem abc_lift_double (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) (three : IntrinsicSum Q h e l)
    (point : AbcPoint Q e o a b c n r) (big : Smaller Q e o l c)
    (pd : CountPrime Q e o d) (odd : ¬ CountDvd Q e o h d)
    (ad : rpow_at Q e o a d x) (bd : rpow_at Q e o b d y)
    (out : AbcPoint Q e o x y z m s) (dd : IntrinsicSum Q d d t)
    (tr : am_mul Q e o t r v) : Within Q e o v s := by
  obtain ⟨i,j,hi,ii,jd⟩ := (abc_lift_parity w two pd.1).mp odd
  have ni : ¬ SameRow Q i o := by
    intro io
    have jo := am_trans (am_rev ((rc_add_zero w io).mp ii)) io
    exact pd.2.2.1 (am_rev ((rc_add_zero w jo).mp (an_swap w jd)))
  obtain ⟨X',Y,Z,_,_,_,_,U,_,_,_,_,_,data⟩ := abc_raised_data w point hi ii jd
  obtain ⟨p,hp,pu,pq,pc⟩ := abc_lift_gain w point two three big hi ni ii jd data
  obtain ⟨ax,by',next,hq,nq,cq,_,hu,ru,_,ug,_⟩ := data
  have ss := (abc_point_unique w next out (rpow_unique w ax ad) (rpow_unique w by' bd)).2.2
  obtain ⟨k,hk,kp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨hc,_,_,_,hr,_⟩ := abc_positive w point
  have pZ := cd_trans w pq ⟨c,hc,aq_comm w cq (cd_axis w hq)⟩
  have dk := abc_lift_order w point hi ii jd pd ax by' next.2.2.2.2.2.1 hp pZ pc hk kp
  have tk := abc_lift_twice w two pd.1 odd hk hp kp dk pd.2.2.1 dd
  have tp := within_trans w tk (show Within Q e o k p from ⟨e,count_one w,kp⟩)
  have tu := within_trans w tp (divisor_within w hp.1
    (fun uo => nq ((am_zero w ug).mpr (.inl uo))) pu)
  exact abc_mul_mono w (count_add w pd.1 pd.1 dd) hr tu (abc_within_self w r) tr
    (am_move w (aq_comm w ru (cd_axis w hu)) am_refl am_refl ss)

#print axioms abc_lift_gain
#print axioms abc_lift_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
