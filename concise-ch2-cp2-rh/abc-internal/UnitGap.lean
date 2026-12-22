import Radical

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n p t x : X}

theorem abc_support_coprime (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (sum : IntrinsicSum Q a b c) (cop : CountCoprime Q e o a b) :
    CountCoprime Q e o a c ∧ CountCoprime Q e o b c :=
  ⟨fun d hd da dc => cop d hd da (cd_diff w hd hb da dc sum),
   fun d hd db dc => cop d hd (cd_diff w hd ha db dc (an_swap w sum)) db⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d l m n p q r s t u v x y z : X}

theorem abc_dvd_power (w : rw_marked Q e o f M D P)
    (ab : CountDvd Q e o a b) (al : rpow_at Q e o a l x) (bl : rpow_at Q e o b l y) :
    CountDvd Q e o x y := by
  obtain ⟨i,hi,ai⟩ := ab
  obtain ⟨j,_,il,_⟩ := rpow_total w (cd_axis w hi) (rpow_count al)
  exact ⟨j,abc_power_count w hi il,(rpow_product w ai al il).mp bl⟩

/-- The same counting quotient remains after cancelling the common
    nonzero factor from both endpoints of a divisibility test. -/
theorem abc_dvd_cancel (w : rw_marked Q e o f M D P)
    (na : ¬ SameRow Q a o) (ab : am_mul Q e o a b x) (ac : am_mul Q e o a c y)
    (xy : CountDvd Q e o x y) (hb : rc_count Q e o b) : CountDvd Q e o b c := by
  obtain ⟨i,hi,xi⟩ := xy
  obtain ⟨j,_,bi⟩ := cd_mul w hb hi
  obtain ⟨k,aj,_⟩ := am_total w (ad_axis w ab) j
  have cj := (am_cancel w na ac aj).mpr (am_assoc w ab bi xi aj)
  exact ⟨i,hi,am_move w bi am_refl am_refl (am_rev cj)⟩

theorem abc_prime_of_power (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hy : rc_count Q e o y)
    (yl : rpow_at Q e o y l z) (pz : CountDvd Q e o p z) : CountDvd Q e o p y := by
  refine rpow_induct yl (fun _ v => CountDvd Q e o p v → CountDvd Q e o p y) ?_ ?_ pz
  · rintro _ _ _ ve ⟨i,hi,pi⟩
    exact (hp.2.2.1 (factor_one w hp.1 hi (am_move w pi am_refl am_refl ve)).1).elim
  intro _ _ _ _ prev ih _ yv div
  exact (count_euclid w hp hy (abc_power_count w hy prev) yv div).elim (fun h => h) ih

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n r s t x y z : X}

/-- A common nonunit divisor of ab and c would put c in a prime
    image already containing one of its summands. -/
theorem abc_split_coprime (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (nc : ¬ SameRow Q c o)
    (cop : CountCoprime Q e o a b) (sum : IntrinsicSum Q a b c)
    (ab : am_mul Q e o a b n) : CountCoprime Q e o n c := by
  obtain ⟨ac,bc⟩ := abc_support_coprime w ha hb sum cop
  intro d hd dn dc
  rcases hs_row_cases w d e with de|ne
  · exact de
  have nd : ¬ SameRow Q d o := by
    obtain ⟨k,_,dk⟩ := dc
    exact fun h => nc ((am_zero w dk).mpr (.inl h))
  obtain ⟨p,hp,pd⟩ := count_prime_factor w hd nd ne
  have pc := cd_trans w pd dc
  rcases count_euclid w hp ha hb ab (cd_trans w pd dn) with pa|pb
  · exact (hp.2.2.1 (ac p hp.1 pa pc)).elim
  exact (hp.2.2.1 (bc p hp.1 pb pc)).elim

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Every count occurs as a gap in the existing two-multiple test.
    Scale the unit witness, retaining both possible orders. -/
theorem abc_gap_exists (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (cop : CountCoprime Q e o a b)
    (hd : rc_count Q e o d) : CountBezout Q e o a b d := by
  obtain ⟨x,y,i,j,hx,hy,ax,by',gap⟩ := (count_coprime_bezout w ha hb).mp cop
  obtain ⟨p,hp,dx⟩ := cd_mul w hd hx
  obtain ⟨q,hq,dy⟩ := cd_mul w hd hy
  obtain ⟨m,_,di⟩ := cd_mul w hd (count_mul w ha hx ax)
  obtain ⟨n,_,dj⟩ := cd_mul w hd (count_mul w hb hy by')
  obtain ⟨_,_,da⟩ := cd_mul w hd ha
  obtain ⟨_,_,db⟩ := cd_mul w hd hb
  refine ⟨p,q,m,n,hp,hq,az_exchange w da (aq_comm w da (cd_axis w ha)) ax dx di,
    az_exchange w db (aq_comm w db (cd_axis w hb)) by' dy dj,?_⟩
  have de := am_one_right w (cd_axis w hd)
  exact gap.elim (fun h => .inl (ag_distrib w h di de dj))
    (fun h => .inr (ag_distrib w h dj de di))

/-- With x already in the a-image, a gap from x to bp belongs
    to that image exactly when p does. This works in both orders. -/
theorem abc_gap_leg (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (cop : CountCoprime Q e o a b) (hp : rc_count Q e o p) (hd : rc_count Q e o d)
    (ax : CountDvd Q e o a x) (bp : am_mul Q e o b p y)
    (gap : IntrinsicSum Q x d y ∨ IntrinsicSum Q y d x) :
    CountDvd Q e o a d ↔ CountDvd Q e o a p := by
  constructor
  · intro ad
    have ay := gap.elim (fun h => cd_add w ax ad h)
      (fun h => cd_diff w ha (count_mul w hb hp bp) ad ax (an_swap w h))
    obtain ⟨_,_,ba⟩ := cd_mul w hb ha
    exact abc_dvd_cancel w nb ba bp (crt_product_dvd w hb ha ba
      (fun k hk kb ka => cop k hk ka kb) ⟨p,hp,bp⟩ ay) ha
  intro ap
  have ay := cd_trans w ap ⟨b,hb,aq_comm w bp (cd_axis w hp)⟩
  exact gap.elim (fun h => cd_diff w ha hd ax ay h) (fun h => cd_diff w ha hd ay ax h)

/-- Compare the two products aq and bp. Adding ap to each
    gives at and cp, so the output sum tests the very same gap. -/
theorem abc_gap_three (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (na : ¬ SameRow Q a o)
    (nb : ¬ SameRow Q b o) (cop : CountCoprime Q e o a b) (sum : IntrinsicSum Q a b c)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q) (pq : IntrinsicSum Q p q t)
    (aq : am_mul Q e o a q x) (bp : am_mul Q e o b p y) (hd : rc_count Q e o d)
    (gap : IntrinsicSum Q x d y ∨ IntrinsicSum Q y d x) :
    (CountDvd Q e o a d ↔ CountDvd Q e o a p) ∧
    (CountDvd Q e o b d ↔ CountDvd Q e o b q) ∧
    (CountDvd Q e o c d ↔ CountDvd Q e o c t) := by
  have hc := count_add w ha hb sum
  have ht := count_add w hp hq pq
  have ac := (abc_support_coprime w ha hb sum cop).1
  obtain ⟨i,_,ap⟩ := cd_mul w ha hp
  obtain ⟨j,_,at'⟩ := cd_mul w ha ht
  obtain ⟨k,_,cp⟩ := cd_mul w hc hp
  have ix := ag_distrib w pq ap aq at'
  have iy := ad_right w (an_group w) sum ap bp cp
  exact ⟨abc_gap_leg w ha hb nb cop hp hd ⟨q,hq,aq⟩ bp gap,
    abc_gap_leg w hb ha na (fun l hl lb la => cop l hl la lb) hq hd ⟨p,hp,bp⟩ aq
      (gap.elim Or.inr Or.inl),
    abc_gap_leg w hc ha na (fun l hl lc la => ac l hl la lc) ht hd ⟨p,hp,cp⟩ at'
      (gap.elim (fun h => .inr (bezout_translate w h ix iy))
        (fun h => .inl (bezout_translate w h iy ix)))⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A witness for the existing two-multiple reading, with its
    coefficients retained. Move both coefficients and their sum
    by the same row r. No condition is placed on any of the outputs. -/
def AbcGapProbe (Q : X → X → Prop) (e o a b r d i j k : X) : Prop :=
  ∃ p q t x y, rc_count Q e o p ∧ rc_count Q e o q ∧ IntrinsicSum Q p q t ∧
    am_mul Q e o a q x ∧ am_mul Q e o b p y ∧
    (IntrinsicSum Q x d y ∨ IntrinsicSum Q y d x) ∧
    am_mul Q e o r p i ∧ am_mul Q e o r q j ∧ am_mul Q e o r t k

theorem abc_probe_total (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hs : rc_count Q e o s) (hd : rc_count Q e o d) :
    ∃ i j k, AbcGapProbe Q e o a b s d i j k := by
  obtain ⟨ha,hb,_,_,cop,_,_,_⟩ := point
  obtain ⟨q,p,x,y,hq,hp,aq,bp,gap⟩ := abc_gap_exists w ha hb cop hd
  obtain ⟨t,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  obtain ⟨i,_,ri⟩ := cd_mul w hs hp
  obtain ⟨j,_,rj⟩ := cd_mul w hs hq
  obtain ⟨k,_,rk⟩ := cd_mul w hs (count_add w hp hq pq)
  exact ⟨i,j,k,p,q,t,x,y,hp,hq,pq,aq,bp,gap,ri,rj,rk⟩

/-- For an arbitrary common multiplier s, the three tests read
    membership of the moved gap in the full product image. -/
theorem abc_probe_iff (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hs : rc_count Q e o s)
    (hd : rc_count Q e o d) (sd : am_mul Q e o s d z)
    (probe : AbcGapProbe Q e o a b s d i j k) :
    CountDvd Q e o n z ↔
      CountDvd Q e o a i ∧ CountDvd Q e o b j ∧ CountDvd Q e o c k := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨ha,hb,na,nb,cop,sum,⟨m,ab,mc⟩,_⟩ := point
  obtain ⟨p,q,t,x,y,hp,hq,pq,aq,bp,gap,rp,rq,rt⟩ := probe
  have hz := count_mul w hs hd sd
  obtain ⟨l,_,rx⟩ := cd_mul w hs (count_mul w ha hq aq)
  obtain ⟨v,_,ry⟩ := cd_mul w hs (count_mul w hb hp bp)
  obtain ⟨_,_,ra⟩ := cd_mul w hs ha
  obtain ⟨_,_,rb⟩ := cd_mul w hs hb
  have aj := az_exchange w ra (aq_comm w ra (cd_axis w ha)) aq rq rx
  have bi := az_exchange w rb (aq_comm w rb (cd_axis w hb)) bp rp ry
  obtain ⟨left,right,both⟩ := abc_gap_three w ha hb na nb cop sum
    (count_mul w hs hp rp) (count_mul w hs hq rq) (ag_distrib w pq rp rq rt) aj bi hz
    (gap.elim (fun h => .inl (ag_distrib w h rx sd ry))
      (fun h => .inr (ag_distrib w h ry sd rx)))
  have hm := count_mul w ha hb ab
  constructor
  · intro nz
    have mz := cd_trans w (show CountDvd Q e o m n from ⟨c,hc,mc⟩) nz
    exact ⟨left.mp (cd_trans w ⟨b,hb,ab⟩ mz),
      right.mp (cd_trans w ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩ mz),
      both.mp (cd_trans w ⟨m,hm,aq_comm w mc (cd_axis w hc)⟩ nz)⟩
  rintro ⟨ai,bj,ck⟩
  have mz := crt_product_dvd w ha hb ab cop (left.mpr ai) (right.mpr bj)
  exact crt_product_dvd w hm hc mc
    (abc_split_coprime w ha hb nc cop sum ab) mz (both.mpr ck)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {A B C U : X → Prop}

/-- Retain every name of every output row of a paired motion
    sending the recovered unit to a. -/
def AbcImage (Q : X → X → Prop) (e o a : X) (I : X → Prop) : Prop :=
  ∃ F G, pmv_pair Q F G ∧ F e a ∧ ∀ x, I x ↔ RowMoved Q (rc_count Q e o) F x

theorem abc_image_exists (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) : ∃ I, AbcImage Q e o a I := by
  obtain ⟨F,G,pair,ea⟩ := (ra_axis w (cd_axis w ha)).resolve_left na
  exact ⟨RowMoved Q (rc_count Q e o) F,F,G,pmv_of pair,ea,fun _ => Iff.rfl⟩

theorem abc_image_read (w : rw_marked Q e o f M D P)
    (image : AbcImage Q e o a A) (x : X) : A x ↔ CountDvd Q e o a x := by
  obtain ⟨F,G,pair,ea,read⟩ := image
  exact (read x).trans (count_image_action w pair ea x)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {A B C : X → Prop}

/-- The same three tests on the coefficients and their sum,
    now with an arbitrary common multiplier. -/
def AbcAccept (Q : X → X → Prop) (e o a b : X) (A B C : X → Prop) (s d : X) : Prop :=
  ∃ i j k, AbcGapProbe Q e o a b s d i j k ∧ A i ∧ B j ∧ C k

theorem abc_accept_iff (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) (hd : rc_count Q e o d) (sd : am_mul Q e o s d z) :
    AbcAccept Q e o a b A B C s d ↔ CountDvd Q e o n z := by
  constructor
  · rintro ⟨i,j,k,probe,ai,bj,ck⟩
    exact (abc_probe_iff w point hs hd sd probe).mpr
      ⟨(abc_image_read w ia i).mp ai,(abc_image_read w ib j).mp bj,(abc_image_read w ic k).mp ck⟩
  intro nz
  obtain ⟨i,j,k,probe⟩ := abc_probe_total w point hs hd
  obtain ⟨ai,bj,ck⟩ := (abc_probe_iff w point hs hd sd probe).mp nz
  exact ⟨i,j,k,probe,(abc_image_read w ia i).mpr ai,(abc_image_read w ib j).mpr bj,
    (abc_image_read w ic k).mpr ck⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n m r j l x : X}

/-- Each prime step increases the length by one and increases each
    individual multiplicity by at most one. -/
theorem abc_length_cap (w : rw_marked Q e o f M D P)
    (len : CountLength Q e o n l) : AbcCap Q e o n l := by
  refine tally_induct w len (AbcCap Q e o) ?_ ?_
  · intro a j ae jo p i _ ti
    have ij := am_trans (tally_unit w ti ae) (am_rev jo)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ij⟩
  intro p a b i k s hp ke ta ih pa ik q t hq tt
  obtain ⟨u,v,tu,hit,uv⟩ := tally_strip w (hit_weight w q) tt hp (tally_input w ta).1 pa
  obtain ⟨d,hd,ud⟩ := ih q u hq tu
  rcases hit with ⟨_,ve⟩|⟨_,vo⟩
  · have iv := (ag_rows w am_refl (am_trans ke (am_rev ve)) am_refl).mp ik
    exact ⟨d,hd,an_swap w (az_rotate w (an_swap w ud) uv iv)⟩
  have ut := (rc_add_zero w vo).mp uv
  have ti : Within Q e o t i := ⟨d,hd,(ag_rows w ut am_refl am_refl).mp ud⟩
  exact within_trans w ti ⟨e,count_one w,(ag_rows w am_refl ke am_refl).mp ik⟩

theorem abc_within_self (w : rw_marked Q e o f M D P) (x : X) : Within Q e o x x :=
  ⟨o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).2⟩

theorem abc_eventual_forward (w : rw_marked Q e o f M D P)
    (rad : AbcRadical Q e o n r) (hm : rc_count Q e o m)
    (mj : rpow_at Q e o m j x) (nx : CountDvd Q e o n x) : CountDvd Q e o r m := by
  refine (rad.2 m hm).mpr ?_
  intro p hp np cover pn
  exact abc_prime_of_power w ((count_image_prime w hp np).mpr cover) hm mj (cd_trans w pn nx)

/-- The length of n works simultaneously for all bases. At every
    exponent from that length onward, the inverse image of the
    multiples of n consists exactly of the multiples of its radical. -/
theorem abc_eventual_bound (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (rad : AbcRadical Q e o n r) :
    ∃ l, CountLength Q e o n l ∧ rc_count Q e o l ∧ AbcCap Q e o n l ∧
      ∀ m j x, rc_count Q e o m → Within Q e o l j → rpow_at Q e o m j x →
        (CountDvd Q e o n x ↔ CountDvd Q e o r m) := by
  obtain ⟨l,len⟩ := tally_exists w (length_weight w) hn nn
  have cap := abc_length_cap w len
  refine ⟨l,len,tally_output w (length_weight w) len,cap,?_⟩
  intro m j x hm lj mj
  refine ⟨abc_eventual_forward w rad hm mj,?_⟩
  intro rm
  obtain ⟨y,_,rj,_⟩ := rpow_total w (cd_axis w rad.1) (rpow_count mj)
  have ny := (abc_cap_iff w hn nn rad rj).mp
    (fun p i hp ti => within_trans w (cap p i hp ti) lj)
  exact cd_trans w ny (abc_dvd_power w rm rj mj)

theorem abc_eventual_iff (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (rad : AbcRadical Q e o n r) (hm : rc_count Q e o m) :
    (∃ j x, rpow_at Q e o m j x ∧ CountDvd Q e o n x) ↔ CountDvd Q e o r m := by
  constructor
  · rintro ⟨j,x,mj,nx⟩
    exact abc_eventual_forward w rad hm mj nx
  intro rm
  obtain ⟨l,_,hl,_,all⟩ := abc_eventual_bound w hn nn rad
  obtain ⟨x,_,ml,_⟩ := rpow_total w (cd_axis w hm) hl
  exact ⟨l,x,ml,(all m l x hm (abc_within_self w l) ml).mpr rm⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {A B C : X → Prop}

/-- Ask if repeatedly applying one multiplier ever gives a joint
    reading of the unit gap. The exponent may depend on the multiplier. -/
def AbcReaches (Q : X → X → Prop) (e o a b : X) (A B C : X → Prop) (s : X) : Prop :=
  ∃ j x, rpow_at Q e o s j x ∧ AbcAccept Q e o a b A B C x e

theorem abc_accept_unit (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) :
    AbcAccept Q e o a b A B C s e ↔ CountDvd Q e o n s :=
  abc_accept_iff w point ia ib ic hs (count_one w) (am_one_right w (cd_axis w hs))

/-- The simultaneous readings on all iterates yield the very same
    image as the immediate images of the original product. -/
theorem abc_reaches_iff (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) :
    AbcReaches Q e o a b A B C s ↔ CountDvd Q e o r s := by
  obtain ⟨_,_,hn,nn,_⟩ := abc_positive w point
  refine Iff.trans ?_ (abc_eventual_iff w hn nn point.2.2.2.2.2.2.2 hs)
  constructor
  · rintro ⟨j,x,sj,hit⟩
    exact ⟨j,x,sj,(abc_accept_unit w point ia ib ic (abc_power_count w hs sj)).mp hit⟩
  rintro ⟨j,x,sj,nx⟩
  exact ⟨j,x,sj,(abc_accept_unit w point ia ib ic (abc_power_count w hs sj)).mpr nx⟩

/-- The least positive multiplier is forced by the unit test.
    No minimality condition is imposed on a probe or its exponent. -/
theorem abc_reaches_least (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) :
    (AbcReaches Q e o a b A B C s ∧
      ∀ t, rc_count Q e o t → (¬ SameRow Q t o) →
        AbcReaches Q e o a b A B C t → Within Q e o s t) ↔ SameRow Q s r := by
  obtain ⟨_,_,_,_,hr,nr,_⟩ := abc_positive w point
  have rr := cd_self w hr
  constructor
  · rintro ⟨hit,least⟩
    have rs := (abc_reaches_iff w point ia ib ic hs).mp hit
    exact count_bound_antisymm w (least r hr nr ((abc_reaches_iff w point ia ib ic hr).mpr rr))
      (divisor_within w hr ns rs)
  intro sr
  refine ⟨(abc_reaches_iff w point ia ib ic hs).mpr (cd_move w rr am_refl (am_rev sr)),?_⟩
  intro t ht nt hit
  exact divisor_within w hs nt
    (cd_move w ((abc_reaches_iff w point ia ib ic ht).mp hit) (am_rev sr) am_refl)

/-- A single exponent works simultaneously for all eventual
    multipliers exactly when it covers every prime multiplicity.
    If it fails, the radical itself witnesses the failure. -/
theorem abc_reaches_at (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hj : rc_count Q e o j) :
    AbcCap Q e o n j ↔
      ∀ s x, rc_count Q e o s → rpow_at Q e o s j x →
        (AbcReaches Q e o a b A B C s ↔ AbcAccept Q e o a b A B C x e) := by
  obtain ⟨_,_,hn,nn,hr,nr,_⟩ := abc_positive w point
  obtain ⟨z,rj,hz,_⟩ := abc_power w hr nr hj
  have cap := abc_cap_iff w hn nn point.2.2.2.2.2.2.2 rj
  constructor
  · intro ok s x hs sx
    refine ⟨?_,fun hit => ⟨j,x,sx,hit⟩⟩
    intro reach
    have rs := (abc_reaches_iff w point ia ib ic hs).mp reach
    exact (abc_accept_unit w point ia ib ic (abc_power_count w hs sx)).mpr
      (cd_trans w (cap.mp ok) (abc_dvd_power w rs rj sx))
  intro all
  have reach := (abc_reaches_iff w point ia ib ic hr).mpr (cd_self w hr)
  exact cap.mpr ((abc_accept_unit w point ia ib ic hz).mp ((all r z hr rj).mp reach))

end

#print axioms abc_support_coprime
#print axioms abc_dvd_power
#print axioms abc_dvd_cancel
#print axioms abc_prime_of_power
#print axioms abc_split_coprime
#print axioms abc_gap_exists
#print axioms abc_gap_leg
#print axioms abc_gap_three
#print axioms AbcGapProbe
#print axioms abc_probe_total
#print axioms abc_probe_iff
#print axioms AbcImage
#print axioms abc_image_exists
#print axioms abc_image_read
#print axioms AbcAccept
#print axioms abc_accept_iff
#print axioms abc_length_cap
#print axioms abc_within_self
#print axioms abc_eventual_forward
#print axioms abc_eventual_bound
#print axioms abc_eventual_iff
#print axioms AbcReaches
#print axioms abc_accept_unit
#print axioms abc_reaches_iff
#print axioms abc_reaches_least
#print axioms abc_reaches_at

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
