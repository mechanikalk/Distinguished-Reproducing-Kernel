import NormDivisors

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Split the same scan at each hit. Exactly one running sum advances,
    and the two sums recover the original reading. -/
theorem op_partition (w : rw_marked Q e o f M D P) {T U : X → Prop}
    (test : ∀ x, rc_count Q e o x → U x ∨ ¬ U x)
    (read : CountRead Q e o T n c s) :
    ∃ j u k a, CountRead Q e o (fun x => T x ∧ U x) n j u ∧
      CountRead Q e o (fun x => T x ∧ ¬ U x) n k a ∧ IntrinsicSum Q u a s := by
  refine read (fun n _ s => ∃ j u k a,
    CountRead Q e o (fun x => T x ∧ U x) n j u ∧
    CountRead Q e o (fun x => T x ∧ ¬ U x) n k a ∧ IntrinsicSum Q u a s) ?_ ?_
  · intro x _ t xo _ to'
    exact ⟨o,t,o,o,count_read_start xo am_refl to',count_read_start xo am_refl am_refl,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2⟩
  rintro x y _ q _ t hx ⟨j,u,k,a,left,right,ua⟩ xy step
  rcases step with ⟨ty,_,qt⟩|⟨ny,_,qt⟩
  · have plus := (an_group w).reversible.toProbeSum.total
    rcases test y (rc_succ hx xy) with hit|miss
    · obtain ⟨l,jl⟩ := plus j e
      obtain ⟨v,uv⟩ := plus u y
      exact ⟨l,v,k,a,count_read_next hx left xy (.inl ⟨⟨ty,hit⟩,jl,uv⟩),
        count_read_next hx right xy (.inr ⟨fun p => p.2 hit,am_refl,am_refl⟩),
        an_swap w (az_rotate w (an_swap w ua) uv qt)⟩
    obtain ⟨l,kl⟩ := plus k e
    obtain ⟨v,av⟩ := plus a y
    exact ⟨j,u,l,v,count_read_next hx left xy (.inr ⟨fun p => miss p.2,am_refl,am_refl⟩),
      count_read_next hx right xy (.inl ⟨⟨ty,miss⟩,kl,av⟩),az_rotate w ua av qt⟩
  exact ⟨j,u,k,a,count_read_next hx left xy (.inr ⟨fun p => ny p.1,am_refl,am_refl⟩),
    count_read_next hx right xy (.inr ⟨fun p => ny p.1,am_refl,am_refl⟩),
    (ag_rows w am_refl am_refl qt).mp ua⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Adding the same row to both sides preserves and reflects a counting gap. -/
theorem op_shift (w : rw_marked Q e o f M D P)
    (ax : IntrinsicSum Q a x u) (ay : IntrinsicSum Q a y v) :
    Within Q e o u v ↔ Within Q e o x y := by
  constructor
  · rintro ⟨k,hk,uk⟩
    obtain ⟨t,xk⟩ := (an_group w).reversible.toProbeSum.total x k
    have ty := (an_group w).cancel (az_rotate w ax xk uk) ay am_refl
    exact ⟨k,hk,(ag_rows w am_refl am_refl ty).mp xk⟩
  rintro ⟨k,hk,xk⟩
  exact ⟨k,hk,bezout_translate w xk ax ay⟩

/-- A lower bound on the multiplier gives a lower bound on the target sum. -/
theorem op_target_bound (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (dp : Within Q e o d p) (dx : am_mul Q e o d x a)
    (px : am_mul Q e o p x b) (bc : Within Q e o b c) : Within Q e o a c := by
  obtain ⟨y,hy,dy⟩ := dp
  obtain ⟨u,hu,yx⟩ := cd_mul w hy hx
  exact within_trans w ⟨u,hu,ad_right w (an_group w) dy dx yx px⟩ bc

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {T U : X → Prop}

/-- At a prescribed hit x, locate the prefix immediately before it. Its
    sum plus x lies within the final sum, even if later visits miss. -/
theorem op_before (w : rw_marked Q e o f M D P) (read : CountRead Q e o T m c s)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hit : ∀ y, SameRow Q x y → T y) (xm : Within Q e o x m) :
    ∃ a j u v, CountRead Q e o T a j u ∧ IntrinsicSum Q a e x ∧
      IntrinsicSum Q u x v ∧ Within Q e o v s := by
  refine (read (fun b k t => CountRead Q e o T b k t ∧
    (Within Q e o x b → ∃ a j u v, CountRead Q e o T a j u ∧ IntrinsicSum Q a e x ∧
      IntrinsicSum Q u x v ∧ Within Q e o v t)) ?_ ?_).2 xm
  · intro a j u ao jo uo
    refine ⟨count_read_start ao jo uo,?_⟩
    rintro ⟨d,hd,xd⟩
    exact (nx (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl ao).mp xd)).1).elim
  rintro a b j u k v ha ⟨old,ih⟩ ab step
  refine ⟨count_read_next ha old ab step,?_⟩
  intro xb
  rcases odd_upper w ab xb with xa|same
  · obtain ⟨r,l,y,z,prefix',rx,yx,zu⟩ := ih xa
    have uv : Within Q e o u v := by
      rcases step with ⟨_,_,ub⟩|⟨_,_,eq⟩
      · exact ⟨b,rc_succ ha ab,ub⟩
      exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩
    exact ⟨r,l,y,z,prefix',rx,yx,within_trans w zu uv⟩
  obtain ⟨_,_,ub⟩ := step.resolve_right (fun h => h.1 (hit b same))
  exact ⟨a,j,u,v,old,(ag_rows w am_refl am_refl (am_rev same)).mp ab,
    (ag_rows w am_refl (am_rev same) am_refl).mp ub,
    o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) v).2⟩

/-- If multiplying each hit by p gives a hit in a second scan, the first
    sum multiplied by p fits inside the second sum. Induct on the first
    scan. At a hit use the target prefix before p*x, so the target of the
    current hit can never have been used for an earlier one. -/
theorem op_scaled (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (send : ∀ x y, rc_count Q e o x → U x → am_mul Q e o p x y → T y ∧ Within Q e o y n)
    (source : CountRead Q e o U m j u) (target : CountRead Q e o T n c s)
    (pu : am_mul Q e o p u r) : Within Q e o r s := by
  have rp := cd_axis w hp
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨l,hl,lp⟩ := (rc_cases hp).resolve_left np
  refine source (fun a _ v => ∀ b k t h, CountRead Q e o T b k t →
    (Within Q e o n b ∨ ∃ d, am_mul Q e o p a d ∧ Within Q e o d b) →
    am_mul Q e o p v h → Within Q e o h t) ?_ ?_ n c s r target
      (.inl ⟨o,rc_null am_refl,(zero n).2⟩) pu
  · intro _ _ v _ _ vo b k t h read _ pv
    exact ⟨t,(count_read_counts w read).2.2,
      (ag_rows w (am_rev ((am_zero w pv).mpr (.inr vo))) am_refl am_refl).mp (zero t).1⟩
  intro a x _ v _ y ha ih ax step b k t h read bound py
  have hx := rc_succ ha ax
  obtain ⟨d,hd,px⟩ := cd_mul w hp hx
  obtain ⟨m,_,pa⟩ := cd_mul w hp ha
  have mp := ag_distrib w ax pa (am_one_right w rp) px
  have restrict : Within Q e o n b ∨ Within Q e o d b := by
    rcases bound with nb|⟨q,pq,z,hz,qz⟩
    · exact .inl nb
    exact .inr ⟨z,hz,(ag_rows w (am_congr w pq px am_refl am_refl) am_refl am_refl).mp qz⟩
  rcases step with ⟨ux,_,vx⟩|⟨_,_,vy⟩
  · have db := restrict.elim (within_trans w (send x d hx ux px).2) id
    have nd : ¬ SameRow Q d o := fun eq => ((am_zero w px).mp eq).elim np (roc_live w ha ax)
    obtain ⟨f',j',u',v',old,fd,ud,vt⟩ := op_before w read hd nd
      (fun _ eq => (send x _ hx ux (am_move w px am_refl am_refl eq)).1) db
    obtain ⟨z,ml⟩ := (an_group w).reversible.toProbeSum.total m l
    have zf := rc_injective w ((rc_add_step w lp ml).mp mp) fd am_refl
    obtain ⟨r',pv,_⟩ := am_total w rp v
    have ru := ih f' j' u' r' old (.inr ⟨m,pa,l,hl,(ag_rows w am_refl am_refl zf).mp ml⟩) pv
    exact within_trans w ((op_shift w (an_swap w (ag_distrib w vx pv px py))
      (an_swap w ud)).mpr ru) vt
  refine ih b k t h read ?_ (am_move w py am_refl (am_rev vy) am_refl)
  exact restrict.elim Or.inl (fun db => .inr ⟨m,pa,within_trans w ⟨p,hp,mp⟩ db⟩)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Compare with any target prefix covering the preimages reached so far.
    At a hit, every earlier product has its preimage strictly before the
    current one, so the shorter prefix suffices for the earlier sum. -/
theorem op_reverse (w : rw_marked Q e o f M D P) {T U : X → Prop}
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (back : ∀ x, rc_count Q e o x → T x →
      ∃ y, rc_count Q e o y ∧ am_mul Q e o p y x ∧ Within Q e o y m ∧
        ∀ y', SameRow Q y y' → U y')
    (src : CountRead Q e o T n c s) (tgt : CountRead Q e o U m j u)
    (pu : am_mul Q e o p u r) : Within Q e o s r := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine src (fun a _ v => ∀ b k t h, CountRead Q e o U b k t →
    (∀ l z, rc_count Q e o l → am_mul Q e o p l z → Within Q e o z a →
      Within Q e o l m → Within Q e o l b) →
    am_mul Q e o p t h → Within Q e o v h) ?_ ?_ m j u r tgt
      (fun _ _ _ _ _ lm => lm) pu
  · intro _ _ v _ _ vo b k t h read _ pt
    exact ⟨h,count_mul w hp (count_read_counts w read).2.2 pt,
      (ag_rows w (am_rev vo) am_refl am_refl).mp (zero h).1⟩
  intro a x _ v _ q ha ih ax step b k t h read cover pt
  rcases step with ⟨tx,_,vx⟩|⟨_,_,vq⟩
  · obtain ⟨y,hy,py,ym,hit⟩ := back x (rc_succ ha ax) tx
    have yb := cover y x hy py ⟨o,rc_null am_refl,(zero x).2⟩ ym
    have ny : ¬ SameRow Q y o := fun yo => roc_live w ha ax ((am_zero w py).mpr (.inr yo))
    obtain ⟨d,j',u',v',old,dy,uy,vt⟩ := op_before w read hy ny hit yb
    obtain ⟨i,_,pj⟩ := cd_mul w hp (count_read_counts w old).2.2
    have vi : Within Q e o v i := by
      refine ih d j' u' i old ?_ pj
      intro l z hl pl za _
      rcases op_bound w hl hy with ly|⟨g,hg,ng,yg⟩
      · rcases odd_upper w dy ly with ld|same
        · exact ld
        have zx := am_congr w pl py am_refl same
        obtain ⟨g,hg,zg⟩ := za
        exact (read_no_back w ⟨e,count_one w,am_one_live w,ax⟩
          ⟨g,hg,(ag_rows w zx am_refl am_refl).mp zg⟩).elim
      obtain ⟨f',hf',pg⟩ := cd_mul w hp hg
      have nf : ¬ SameRow Q f' o := fun fo => ((am_zero w pg).mp fo).elim np ng
      exact (read_no_back w ⟨f',hf',nf,ag_distrib w yg py pg pl⟩
        (within_trans w za ⟨e,count_one w,ax⟩)).elim
    obtain ⟨l,pv,_⟩ := am_total w (cd_axis w hp) v'
    have ql := (op_shift w (an_swap w vx) (an_swap w (ag_distrib w uy pj py pv))).mpr vi
    obtain ⟨g,hg,vg⟩ := vt
    obtain ⟨z,hz,pg⟩ := cd_mul w hp hg
    exact within_trans w ql ⟨z,hz,ag_distrib w vg pv pg pt⟩
  obtain ⟨g,hg,vg⟩ := ih b k t h read (fun l z hl pl za =>
    cover l z hl pl (within_trans w za ⟨e,count_one w,ax⟩)) pt
  exact ⟨g,hg,(ag_rows w vq am_refl am_refl).mp vg⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Removing the greatest power of p leaves a positive cofactor.
    A further p in that cofactor would make the next power divide n. -/
theorem op_strip (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    ∃ k d m, CountMultiplicity Q e o p n k ∧ rpow_at Q e o p k d ∧
      rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ am_mul Q e o d m n ∧ ¬ CountDvd Q e o p m := by
  obtain ⟨k,tk⟩ := tally_exists w (hit_weight w p) hn nn
  obtain ⟨⟨d,pk,m,hm,dm⟩,top⟩ := multiplicity_greatest w hp tk
  refine ⟨k,d,m,tk,pk,hm,fun mo => nn ((am_zero w dm).mpr (.inr mo)),dm,?_⟩
  rintro ⟨u,hu,pu⟩
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨a,dp,_⟩ := am_total w (ad_axis w dm) p
  have pj := rpow_succ pk kj (aq_comm w dp (cd_axis w hp.1))
  exact read_no_back w ⟨e,count_one w,am_one_live w,kj⟩
    (top j a pj ⟨u,hu,am_compose w dp pu dm⟩)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A factor missed by the prime contributes zero to its multiplicity.
    The prime power therefore passes the same test on the other factor. -/
theorem op_power_cancel (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k d) (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (na : ¬ CountDvd Q e o p a) (ab : am_mul Q e o a b s) (ds : CountDvd Q e o d s) :
    CountDvd Q e o d b := by
  rcases hs_row_cases w b o with bo|nb
  · have hd := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
    exact cd_zero w hd bo
  have live : ¬ SameRow Q a o := fun ao => na (cd_zero w hp.1 ao)
  obtain ⟨j,ta⟩ := tally_exists w (hit_weight w p) ha live
  obtain ⟨m,tb⟩ := tally_exists w (hit_weight w p) hb nb
  have jo := (hs_row_cases w j o).resolve_right
    (fun nj => na ((multiplicity_support w hp ta).mpr nj))
  have jm : IntrinsicSum Q j m m := an_swap w ((rc_add_zero w jo).mpr am_refl)
  have ts := tally_product w ta tb ab jm
  exact (multiplicity_power_test w hp tb pow).mpr ((multiplicity_power_test w hp ts pow).mp ds)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Cancel the common factor of a hit and the endpoint. -/
theorem op_unscale (w : rw_marked Q e o f M D P) (np : ¬ SameRow Q p o)
    (hx : rc_count Q e o x) (px : am_mul Q e o p x y)
    (pm : am_mul Q e o p m n) (yn : CountDvd Q e o y n) : CountDvd Q e o x m := by
  obtain ⟨k,hk,yk⟩ := yn
  obtain ⟨u,_,xk⟩ := cd_mul w hx hk
  obtain ⟨v,pu,_⟩ := am_total w (ad_axis w px) u
  have um := (am_cancel w np pu pm).mpr (am_rev (am_assoc w px xk yk pu))
  exact ⟨k,hk,am_move w xk am_refl am_refl um⟩

/-- If p does not divide x, removing one p from the endpoint preserves
    the divisibility test. This uses the recovered prime product test. -/
theorem op_peel (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m n)
    (hx : rc_count Q e o x) (miss : ¬ CountDvd Q e o p x)
    (xn : CountDvd Q e o x n) : CountDvd Q e o x m := by
  obtain ⟨k,hk,xk⟩ := xn
  obtain ⟨u,hu,pu⟩ := (count_euclid w hp hx hk xk ⟨m,hm,pm⟩).resolve_left miss
  obtain ⟨y,_,px⟩ := cd_mul w hp.1 hx
  have yu := am_compose w (aq_comm w px (cd_axis w hx)) pu xk
  exact op_unscale w hp.2.1 hx px pm ⟨u,hu,yu⟩

/-- In n = p^k*m, with p absent from m, the hits not divisible by p
    are exactly the divisors of m. Both tests use the original scan. -/
theorem op_base_hits (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k d) (hm : rc_count Q e o m) (miss : ¬ CountDvd Q e o p m)
    (dm : am_mul Q e o d m n) (hx : rc_count Q e o x) :
    (CountDvd Q e o x n ∧ ¬ CountDvd Q e o p x) ↔ CountDvd Q e o x m := by
  refine ⟨?_,fun xm => ⟨cd_trans w xm ⟨d,(tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1,
    aq_comm w dm (cd_axis w hm)⟩,fun px => miss (cd_trans w px xm)⟩⟩
  rintro ⟨xn,free⟩
  refine rpow_induct pow (fun _ a => ∀ b, am_mul Q e o a m b → CountDvd Q e o x b →
    CountDvd Q e o x m) ?_ ?_ n dm xn
  · intro _ a _ ae b am xb
    exact cd_move w xb am_refl (am_congr w am am_one_left ae am_refl)
  intro j _ a b old ih _ pa z bm xz
  obtain ⟨y,hy,ay⟩ := cd_mul w ((tally_input w ((multiplicity_power w hp old p).1 am_refl)).1) hm
  obtain ⟨u,pu,_⟩ := am_total w (cd_axis w hp.1) y
  have py := am_move w pu am_refl am_refl (am_rev (am_assoc w pa ay bm pu))
  exact ih y ay (op_peel w hp hy py hx free xz)

/-- The part of the scan on multiples of p has sum p times the
    sum at m. Each hit in either direction has a matching visit. -/
theorem op_multiples (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pm : am_mul Q e o p m n) (nn : ¬ SameRow Q n o)
    (base : DivisorRead Q e o m j u)
    (hits : CountRead Q e o (fun x => CountDvd Q e o x n ∧ CountDvd Q e o p x) n c s) :
    am_mul Q e o p u s := by
  obtain ⟨r,_,pu⟩ := cd_mul w hp.1 (count_read_counts w base.2).2.2
  have rs : Within Q e o r s := by
    refine op_scaled w hp.1 hp.2.1 ?_ base.2 hits pu
    rintro x y hx ⟨k,hk,xk⟩ px
    have yn : CountDvd Q e o y n := ⟨k,hk,am_compose w px xk pm⟩
    exact ⟨⟨yn,x,hx,px⟩,divisor_within w (count_mul w hp.1 hx px) nn yn⟩
  have sr : Within Q e o s r := by
    refine op_reverse w hp.1 hp.2.1 ?_ hits base.2 pu
    rintro y _ ⟨yn,x,hx,px⟩
    have xm := op_unscale w hp.2.1 hx px pm yn
    exact ⟨x,hx,px,divisor_within w hx base.1 xm,fun _ eq => cd_move w xm eq am_refl⟩
  exact am_move w pu am_refl am_refl (count_bound_antisymm w rs sr)

/-- The remaining sum is read directly at the bottom of the chains. -/
theorem op_bottom (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k d) (free : ¬ CountDvd Q e o p m)
    (dm : am_mul Q e o d m n) (nn : ¬ SameRow Q n o) (base : DivisorRead Q e o m j u)
    (hits : CountRead Q e o (fun x => CountDvd Q e o x n ∧ ¬ CountDvd Q e o p x) n c s) :
    SameRow Q s u := by
  have hm := (count_read_counts w base.2).1
  apply count_bound_antisymm w
  · refine op_scaled w (count_one w) (am_one_live w) ?_ hits base.2 am_one_left
    intro x y hx hit xy
    have xm := (op_base_hits w hp pow hm free dm hx).mp hit
    have eq := am_congr w am_one_left xy am_refl am_refl
    have ym := cd_move w xm eq am_refl
    exact ⟨ym,divisor_within w (count_move w hx eq) base.1 ym⟩
  refine op_scaled w (count_one w) (am_one_live w) ?_ base.2 hits am_one_left
  intro x y hx xm xy
  have eq := am_congr w am_one_left xy am_refl am_refl
  have hy := count_move w hx eq
  have hit := (op_base_hits w hp pow hm free dm hy).mpr (cd_move w xm eq am_refl)
  exact ⟨hit,divisor_within w hy nn hit.1⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Split the reading at n = p*m by whether the hit itself is a multiple
    of p. The remainder is the bottom reading of the same chains. -/
theorem op_recurrence (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k d) (free : ¬ CountDvd Q e o p a)
    (da : am_mul Q e o d a n) (pm : am_mul Q e o p m n)
    (bottom : DivisorRead Q e o a h b) (prev : DivisorRead Q e o m j u)
    (read : DivisorRead Q e o n c s) :
    ∃ r, am_mul Q e o p u r ∧ IntrinsicSum Q r b s := by
  obtain ⟨i,r,l,v,high,low,rv⟩ := op_partition w (U := CountDvd Q e o p)
    (fun _ => cd_decide w hp.1) read.2
  have vb := op_bottom w hp pow free da read.1 bottom low
  exact ⟨r,op_multiples w hp pm read.1 prev high,(ag_rows w am_refl vb am_refl).mp rv⟩

/-- The scans at p^k*m and at p^k have the same recurrence. Comparing
    them forces the factor of the sum contributed by the whole p-chain. -/
theorem op_chain_product (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k d) (free : ¬ CountDvd Q e o p m)
    (dm : am_mul Q e o d m n) (power : DivisorRead Q e o d h b)
    (base : DivisorRead Q e o m j u) (read : DivisorRead Q e o n c s) :
    (¬ CountDvd Q e o p b) ∧ am_mul Q e o b u s := by
  have hm := (count_read_counts w base.2).1
  have unit := (divisor_read_unit w)
  have pe : ¬ CountDvd Q e o p e := by
    rintro ⟨v,hv,pv⟩
    exact hp.2.2.1 (factor_one w hp.1 hv pv).1
  refine rpow_induct pow (fun _ x => ∀ n h b c s, am_mul Q e o x m n →
    DivisorRead Q e o x h b → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o p b) ∧ am_mul Q e o b u s) ?_ ?_ n h b c s dm power read
  · intro _ x _ xe y _ a _ v xy first last
    have ae := (divisor_read_unique w first unit xe).2
    have ym := am_congr w xy am_one_left xe am_refl
    have vu := (divisor_read_unique w last base ym).2
    exact ⟨fun pa => pe (cd_move w pa am_refl ae),
      am_move w am_one_left (am_rev ae) am_refl (am_rev vu)⟩
  intro k l x y px ih kl py z _ a _ v yz first last
  have hx := (tally_input w ((multiplicity_power w hp px p).1 am_refl)).1
  have nx : ¬ SameRow Q x o := fun xo => first.1 ((am_zero w py).mpr (.inr xo))
  obtain ⟨t,ht,xm⟩ := cd_mul w hx hm
  have nt : ¬ SameRow Q t o := fun to' => ((am_zero w xm).mp to').elim nx base.1
  obtain ⟨g,pg,_⟩ := am_total w (cd_axis w hp.1) t
  have pt := am_move w pg am_refl am_refl (am_rev (am_assoc w py xm yz pg))
  obtain ⟨c',i,rx,_,hi,_⟩ := divisor_read_exists w hx nx
  obtain ⟨j',f',rt,_,_,_⟩ := divisor_read_exists w ht nt
  have prod := (ih t c' i j' f' xm rx rt).2
  have pl := rpow_succ px kl py
  obtain ⟨r,pi,re⟩ := op_recurrence w hp pl pe (am_one_right w (ad_axis w yz)) py unit rx first
  obtain ⟨s',pf,su⟩ := op_recurrence w hp pl free yz pt base rt last
  refine ⟨fun pa => pe (cd_diff w hp.1 (count_one w) ⟨i,hi,pi⟩ pa re),?_⟩
  obtain ⟨v',av,_⟩ := am_total w (cd_axis w (count_read_counts w first.2).2.2) u
  have sum := ad_right w (an_group w) re (am_compose w pi prod pf) am_one_left av
  exact am_move w av am_refl am_refl ((an_group w).single sum su)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A proper multiple of a positive row reaches at least its double. -/
theorem op_twice (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (nt : ¬ SameRow Q t o) (pt : CountDvd Q e o p t) (diff : ¬ SameRow Q t p)
    (pp : IntrinsicSum Q p p s) : Within Q e o s t := by
  obtain ⟨k,hk,pk⟩ := pt
  have nk : ¬ SameRow Q k o := fun ko => nt ((am_zero w pk).mpr (.inr ko))
  obtain ⟨j,hj,jk⟩ := (rc_cases hk).resolve_left nk
  have nj : ¬ SameRow Q j o := by
    intro jo
    have ke := am_rev ((rc_add_zero w jo).mp (an_swap w jk))
    exact diff (am_congr w pk (am_one_right w (cd_axis w hp)) am_refl ke)
  obtain ⟨h,hh,hj'⟩ := (rc_cases hj).resolve_left nj
  obtain ⟨c,hc,ph⟩ := cd_mul w hp hh
  obtain ⟨r,_,pj⟩ := cd_mul w hp hj
  have pe := am_one_right w (cd_axis w hp)
  exact ⟨c,hc,an_swap w (az_rotate w (ag_distrib w hj' ph pe pj) pp
    (ag_distrib w jk pj pe pk))⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Cancel the common factor in the Gaussian product, without
    identifying quotients that only have the same norm. -/
theorem op_factor_step (w : rw_marked Q e o f M D P)
    (ng : ¬ SameRow Q g o) (hh : Gaussian Q e o i h)
    (gh : am_mul Q e o g h r) (ga : am_mul Q e o g a v) :
    Divides Q e o i h a ↔ Divides Q e o i r v := by
  constructor
  · rintro ⟨u,hu,hu'⟩
    exact ⟨u,hu,am_compose w gh hu' ga⟩
  rintro ⟨u,hu,ru⟩
  obtain ⟨c,hc,_⟩ := am_total w (gaussian_axis w hh) u
  obtain ⟨l,gc,_⟩ := am_total w (ad_axis w gh) c
  have ca := (am_cancel w ng gc ga).mpr (am_rev (am_assoc w gh hc ru gc))
  exact ⟨u,hu,am_move w hc am_refl am_refl ca⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Fix two actual divisors of the same point. Their product survives
    exactly when the count scan includes the product of their norms. -/
theorem op_product (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z)
    (pq : am_mul Q e o p q n) (hg : Gaussian Q e o i g) (hh : Gaussian Q e o i h)
    (gz : Divides Q e o i g z) (hz : Divides Q e o i h z)
    (gp : NormAt Q e o g p) (hq : NormAt Q e o h q) (gh : am_mul Q e o g h r) :
    CountDvd Q e o n b ↔ Divides Q e o i r z := by
  obtain ⟨u,hu,gu⟩ := gz
  obtain ⟨t,ut,_⟩ := gaussian_norm w hi hu
  have zb := (op_line w hi hx xx ae xi).2.1
  have pt := norm_mul w gp ut gu zb
  have nb := roc_live w (count_mul w hx hx xx) ae
  have np : ¬ SameRow Q p o := fun po => nb ((am_zero w pt).mpr (.inl po))
  have ng : ¬ SameRow Q g o := fun go => np ((norm_zero w gp).mpr go)
  have uz : Divides Q e o i u z := ⟨g,hg,aq_comm w gu (gaussian_axis w hu)⟩
  obtain ⟨_,hq',hq''⟩ := gaussian_norm w hi hh
  have cq := count_move w hq'' (norm_unique w hq' hq)
  have step := (op_reflect w hi hx xi zb nb hh hu hz uz hq ut).trans
    (op_factor_step w ng hh gh gu)
  refine Iff.trans ?_ step
  constructor
  · exact op_unscale w np cq pq pt
  rintro ⟨c,hc,qc⟩
  exact ⟨c,hc,am_compose w pq qc pt⟩

/-- Recover the two oriented factors from the single product hit.
    No divisibility of a specified Gaussian representative is assumed. -/
theorem op_pair (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q) (pq : am_mul Q e o p q n) :
    CountDvd Q e o n b ↔ ∃ g h r, Gaussian Q e o i g ∧ Gaussian Q e o i h ∧
      NormAt Q e o g p ∧ NormAt Q e o h q ∧ am_mul Q e o g h r ∧ Divides Q e o i r z := by
  constructor
  · intro nb
    have lift := (op_divisors w hi hx xx ae xi).1
    obtain ⟨g,hg,gz,gp⟩ := (lift p hp).2.2.mp (cd_trans w ⟨q,hq,pq⟩ nb)
    obtain ⟨h,hh,hz,hq'⟩ := (lift q hq).2.2.mp
      (cd_trans w ⟨p,hp,aq_comm w pq (cd_axis w hq)⟩ nb)
    obtain ⟨r,gh,_⟩ := am_total w (gaussian_axis w hg) h
    exact ⟨g,h,r,hg,hh,gp,hq',gh,(op_product w hi hx xx ae xi pq hg hh gz hz gp hq' gh).mp nb⟩
  rintro ⟨g,h,r,hg,hh,gp,hq',gh,rz⟩
  have gz := divides_trans w hi ⟨h,hh,gh⟩ rz
  have hz := divides_trans w hi ⟨g,hg,aq_comm w gh (gaussian_axis w hh)⟩ rz
  exact (op_product w hi hx xx ae xi pq hg hh gz hz gp hq' gh).mpr rz

/-- The two witnesses can be the very same divisor when the hit is a square. -/
theorem op_repeated (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z)
    (hp : rc_count Q e o p) (pp : am_mul Q e o p p n) :
    CountDvd Q e o n b ↔ ∃ g r, Gaussian Q e o i g ∧ NormAt Q e o g p ∧
      am_mul Q e o g g r ∧ Divides Q e o i r z := by
  constructor
  · intro nb
    obtain ⟨g,hg,gz,gp⟩ := ((op_divisors w hi hx xx ae xi).1 p hp).2.2.mp
      (cd_trans w ⟨p,hp,pp⟩ nb)
    obtain ⟨r,gg,_⟩ := am_total w (gaussian_axis w hg) g
    exact ⟨g,r,hg,gp,gg,(op_product w hi hx xx ae xi pp hg hg gz gz gp gp gg).mp nb⟩
  rintro ⟨g,r,hg,gp,gg,rz⟩
  exact (op_pair w hi hx xx ae xi hp hp pp).mpr ⟨g,g,r,hg,hg,gp,gp,gg,rz⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Split the given norm itself. The second alternative produces both
    factors of the given point and a prime return gap at most x. -/
theorem op_dichotomy (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z) :
    CountPrime Q e o b ∨
      ∃ p q g h, CountPrime Q e o p ∧ Within Q e o p x ∧ rc_count Q e o q ∧
        (¬ SameRow Q q e) ∧ am_mul Q e o p q b ∧
        Gaussian Q e o i g ∧ Gaussian Q e o i h ∧ NormAt Q e o g p ∧ NormAt Q e o h q ∧
        am_mul Q e o g h z ∧ (¬ CountPrime Q e o b) := by
  have ha := count_mul w hx hx xx
  have nb := roc_live w ha ae
  have na : ¬ SameRow Q a o := fun ao => ((am_zero w xx).mp ao).elim nx nx
  have ub : ¬ SameRow Q b e := fun be => na
    (rc_injective w ae ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 be)
  rcases count_split w (rc_succ ha ae) nb ub with prime|⟨r,s,hr,hs,rs,ur,us⟩
  · exact .inl prime
  right
  have takePrime : ∀ u, rc_count Q e o u → (¬ SameRow Q u e) →
      CountDvd Q e o u b → Within Q e o u x →
      ∃ p, CountPrime Q e o p ∧ Within Q e o p x ∧ CountDvd Q e o p b := by
    intro u hu ne div bound
    have nu : ¬ SameRow Q u o := by
      obtain ⟨_,_,prod⟩ := div
      exact fun uo => nb ((am_zero w prod).mpr (.inl uo))
    obtain ⟨p,hp,pu⟩ := count_prime_factor w hu nu ne
    exact ⟨p,hp,within_trans w (divisor_within w hp.1 nu pu) bound,cd_trans w pu div⟩
  obtain ⟨p,hp,px,pb⟩ := (op_small w hx nx xx ae hr hs rs).elim
    (takePrime r hr ur ⟨s,hs,rs⟩)
    (takePrime s hs us ⟨r,hr,aq_comm w rs (cd_axis w hs)⟩)
  obtain ⟨g,hg,⟨h,hh,gh⟩,gp⟩ := ((op_divisors w hi hx xx ae xi).1 p hp.1).2.2.mp pb
  obtain ⟨q,hq,cq⟩ := gaussian_norm w hi hh
  have pq := norm_mul w gp hq gh (op_line w hi hx xx ae xi).2.1
  have uq : ¬ SameRow Q q e := by
    intro qe
    have bp := am_congr w pq (am_one_right w (cd_axis w hp.1)) am_refl qe
    obtain ⟨d,hd,pd⟩ := within_trans w px (count_square_bound w hx xx)
    exact read_no_back w ⟨e,count_one w,am_one_live w,ae⟩
      ⟨d,hd,(ag_rows w (am_rev bp) am_refl am_refl).mp pd⟩
  exact ⟨p,q,g,h,hp,px,cq,uq,pq,hg,hh,gp,hq,gh,
    fun prime => (op_sieve w hx nx xx ae).mp prime p hp px pb⟩

end

#print axioms op_partition
#print axioms op_shift
#print axioms op_target_bound
#print axioms op_before
#print axioms op_scaled
#print axioms op_reverse
#print axioms op_strip
#print axioms op_power_cancel
#print axioms op_unscale
#print axioms op_peel
#print axioms op_base_hits
#print axioms op_multiples
#print axioms op_bottom
#print axioms op_recurrence
#print axioms op_chain_product
#print axioms op_twice
#print axioms op_factor_step
#print axioms op_product
#print axioms op_pair
#print axioms op_repeated
#print axioms op_dichotomy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
