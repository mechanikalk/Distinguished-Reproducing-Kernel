import OPDoubleSquare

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

/-- If p exceeds m, a quotient reaching ten would make the square
    plus one at least ten steps above 10m. The square is at most 10m,
    so the even quotient is two. Adding 2r completes the square. -/
theorem op_gap_ten (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (ten : IntrinsicSum Q g g k) (hm : rc_count Q e o m)
    (gm : am_mul Q e o k m v) (hg : Within Q e o a v)
    (hr : rc_count Q e o r) (hp : CountPrime Q e o p) (mp : Smaller Q e o m p)
    (rr : am_mul Q e o r r a) (ae : IntrinsicSum Q a e b) (pn : CountDvd Q e o p b)
    (od : ¬ CountDvd Q e o d r) (odd : ¬ CountDvd Q e o d p)
    (pr : IntrinsicSum Q p r x) (dx : IntrinsicSum Q x x j) :
    ∃ z, rc_count Q e o z ∧ IntrinsicSum Q r e z ∧ am_mul Q e o z z j := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      (law.reversible.toProbeSum.zero (ra_origin w) e).1 de),fun _ _ hi hj => factor_two w hi hj two⟩
  obtain ⟨q,hq,pq⟩ := pn
  have db := (op_square_odd w two hr od rr ae).1
  have dq := (count_euclid w pd hp.1 hq pq db).resolve_left odd
  have qd : SameRow Q q d := by
    apply (op_mirror_pair_gap w two three four five ten hr rr ae dq
      ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩).resolve_right
    intro kq
    have ht := rc_succ hd three
    have hl := rc_succ ht four
    have hg' := rc_succ hl five
    have hk := count_add w hg' hg' ten
    obtain ⟨c,hc,nc,mc⟩ := mp
    obtain ⟨i,_,kc⟩ := cd_mul w hk hc
    obtain ⟨s,_,kp⟩ := cd_mul w hk (count_add w hm hc mc)
    have vi := ag_distrib w mc gm kc kp
    have sb := op_within_mul w hp.1 kq (aq_comm w kp (cd_axis w hp.1)) pq
    obtain ⟨n,ve⟩ := plus v e
    have bn := (op_shift w (an_swap w ae) (an_swap w ve)).mpr hg
    have ie := (op_shift w vi ve).mp (within_trans w sb bn)
    obtain ⟨w',hw,we⟩ := (rc_cases hc).resolve_left nc
    obtain ⟨z,hz,kw⟩ := cd_mul w hk hw
    have ki : Within Q e o k i :=
      ⟨z,hz,an_swap w (ag_distrib w we kw (am_one_right w (cd_axis w hk)) kc)⟩
    exact read_no_back w ⟨l,hl,roc_live w ht four,an_swap w five⟩
      (within_trans w ⟨g,hg',ten⟩ (within_trans w ki ie))
  have pp := (ri_double w two).mp (am_move w (aq_comm w pq (cd_axis w hq)) qd am_refl am_refl)
  obtain ⟨z,re⟩ := plus r e
  have hz := rc_succ hr re
  obtain ⟨y,_,rz⟩ := cd_mul w hr hz
  obtain ⟨c,_,zz⟩ := cd_mul w hz hz
  have ar := ag_distrib w re rr (am_one_right w (cd_axis w hr)) rz
  have yz := ad_right w law re rz am_one_left zz
  obtain ⟨i,ri⟩ := plus r r
  have bi := raq_medial w ar (an_swap w re) ae ri yz
  have bj := raq_medial w pr pr pp ri dx
  exact ⟨z,hz,re,am_move w zz am_refl am_refl (law.single bi bj)⟩

#print axioms op_gap_ten
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
