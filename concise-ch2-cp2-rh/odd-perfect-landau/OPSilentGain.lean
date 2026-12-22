import OPSilentClass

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

/-- A common divisor of the first count and the half-gap
    supplies two copies to the product. -/
theorem op_silent_copy (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (_hx : rc_count Q e o x) (hy : rc_count Q e o y) (hq : rc_count Q e o q)
    (dq : am_mul Q e o d q z) (xy : IntrinsicSum Q x z y)
    (ha : OPSilent Q e o a) (ax : CountDvd Q e o a x) (aq : CountDvd Q e o a q)
    (mul : am_mul Q e o x y u) (aa : am_mul Q e o a a i) : CountDvd Q e o i u := by
  have az := cd_trans w aq ⟨d,rc_succ (count_one w) two,aq_comm w dq (cd_axis w hq)⟩
  exact op_pair_dvd w ha.1 hy ax (cd_add w ax az xy) aa mul

/-- After cancelling the common factor the odd pair still has
    twice an odd count between its two entries. The missed prime
    therefore contributes beyond both copies of the factor. -/
theorem op_silent_gain (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (_hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ox : ¬ CountDvd Q e o d x) (hq : rc_count Q e o q) (oq : ¬ CountDvd Q e o d q)
    (dq : am_mul Q e o d q z) (xy : IntrinsicSum Q x z y)
    (ha : OPSilent Q e o a) (ax : CountDvd Q e o a x) (aq : CountDvd Q e o a q)
    (mul : am_mul Q e o x y u) (aa : am_mul Q e o a a i) (ii : IntrinsicSum Q i i c) :
    ∃ b, OPSilent Q e o b ∧ CountDvd Q e o b u ∧ Within Q e o c b := by
  have hd := rc_succ (count_one w) two
  obtain ⟨m,hm,am⟩ := id ax
  obtain ⟨n,hn,an⟩ := aq
  obtain ⟨r,hr,dn⟩ := cd_mul w hd hn
  have ar := op_reassociate w an (aq_comm w dn (cd_axis w hn))
    (aq_comm w dq (cd_axis w hq))
  obtain ⟨s,mr⟩ := (an_group w).reversible.toProbeSum.total m r
  have hs := count_add w hm hr mr
  obtain ⟨v,_,av⟩ := cd_mul w ha.1 hs
  have ay := am_move w av am_refl am_refl ((an_group w).single (ag_distrib w mr am ar av) xy)
  have om : ¬ CountDvd Q e o d m := fun dm =>
    ox (cd_trans w dm ⟨a,ha.1,aq_comm w am (cd_axis w hm)⟩)
  have on' : ¬ CountDvd Q e o d n := fun hit =>
    oq (cd_trans w hit ⟨a,ha.1,aq_comm w an (cd_axis w hn)⟩)
  have os : ¬ CountDvd Q e o d s := fun ds => om (cd_diff w hd hm ⟨n,hn,dn⟩ ds (an_swap w mr))
  obtain ⟨p,hp,hit,miss⟩ := op_silent_pair w two three four hm hs om os hn on' dn mr
  have hi := op_silent_mul w ha ha aa
  obtain ⟨b,_,ip⟩ := cd_mul w hi.1 hp.1
  have hb := op_silent_mul w hi (op_silent_prime w hp miss) ip
  have ib : CountDvd Q e o i b := ⟨p,hp.1,ip⟩
  have diff : ¬ SameRow Q b i := fun bi => hp.2.2.1 ((am_cancel w hi.2.1 ip
    (am_one_right w (cd_axis w hi.1))).mpr bi)
  refine ⟨b,hb,?_,op_twice w hi.1 hb.2.1 ib diff ii⟩
  obtain ⟨j,hj,ap⟩ := cd_mul w ha.1 hp.1
  have aj := op_reassociate w aa ap ip
  rcases hit with ⟨k,hk,pk⟩|⟨k,hk,pk⟩
  · exact op_pair_dvd w ha.1 hy ⟨k,hk,am_compose w ap pk am⟩ ⟨s,hs,ay⟩
      (aq_comm w aj (cd_axis w hj)) mul
  exact op_pair_dvd w hj hy ax ⟨k,hk,am_compose w ap pk ay⟩ aj mul

#print axioms op_silent_copy
#print axioms op_silent_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
