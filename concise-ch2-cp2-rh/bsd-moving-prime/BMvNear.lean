import BPgReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Both interpolation endpoints are at most two steps below the
    scaled threshold. Three positive increments leave one to ensure
    that even the earlier endpoint is positive. -/
theorem bmv_near_back (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (ac : IntrinsicSum Q a s c) (cd : IntrinsicSum Q c s d) (db : IntrinsicSum Q d s b)
    (late : ∀ q, am_mul Q e o p b q → Within Q e o q n)
    (hi : rc_count Q e o i) (near : BENear Q e o p n i) :
    Within Q e o a i ∧ ¬ SameRow Q i o := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hc := count_add w ha hs ac
  have hd := count_add w hc hs cd
  obtain ⟨x,y,z,pi',_,xp,yp,nz⟩ := near
  obtain ⟨u,_,pc⟩ := cd_mul w hp.1 hc
  obtain ⟨v,_,pd⟩ := cd_mul w hp.1 hd
  obtain ⟨q,_,pb⟩ := cd_mul w hp.1 (count_add w hd hs db)
  obtain ⟨t,_,ps⟩ := cd_mul w hp.1 hs
  have pt := be_mono w hp.1 (be_pos w hs ns) (am_one_right w (cd_axis w hp.1)) ps
  obtain ⟨l,vp⟩ := plus v p
  obtain ⟨m,up⟩ := plus u p
  have lq := bds_harmonic_add w (bo_inside w) pt vp (ag_distrib w db pd ps pb)
  have mv := bds_harmonic_add w (bo_inside w) pt up (ag_distrib w cd pc ps pd)
  have vy := be_skip w vp yp (within_trans w lq (within_trans w (late q pb) nz))
  have ci := be_order w hp.1 hp.2.1 hc hi pc pi' (be_skip w up xp (within_trans w mv vy))
  refine ⟨within_trans w ⟨s,hs,ac⟩ ci,?_⟩
  obtain ⟨j,hj,sj⟩ := within_trans w ⟨a,ha,an_swap w ac⟩ ci
  exact fun io => ns (ro_proper w (roc_nonnegative w hs) (roc_nonnegative w hj)
    ((ag_rows w am_refl am_refl io).mp sj)).1

/-- Fix the cutoff before choosing the prime. One stride costs one
    factor of p in the endpoint and gains the same factor in the test. -/
theorem bmv_near (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (old : BEAfter Q e o F k r) :
    ∃ b, rc_count Q e o b ∧ ∀ p n j y, CountPrime Q e o p → rc_count Q e o n →
      ¬ SameRow Q n o → am_mul Q e o p k j →
      (∀ c, am_mul Q e o p b c → Within Q e o c n) →
      BKAt Q e o F n p y → BEBox Q e o j r n y := by
  obtain ⟨a,ha,all⟩ := old
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,ac⟩ := plus a e
  obtain ⟨d,cd⟩ := plus c e
  obtain ⟨b,db⟩ := plus d e
  refine ⟨b,rc_succ (rc_succ (rc_succ ha ac) cd) db,?_⟩
  intro p n j y hp hn nn pk late obs
  refine be_stride w data hp.1 hp.2.1 hk hr pk hn nn ?_ obs
  intro i u hi near read
  obtain ⟨ai,ni⟩ := bmv_near_back w hp ha (count_one w) (am_one_live w) ac cd db late hi near
  exact all i u hi ni ai read

/-- A second three-unit allowance works for every prime. Its scaled
    increments have size p, covering both endpoints of the outer stride. -/
theorem bmv_pair (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (old : BEAfter Q e o F k r) :
    ∃ b, rc_count Q e o b ∧ ∀ p n j l y z, CountPrime Q e o p → rc_count Q e o n →
      ¬ SameRow Q n o → am_mul Q e o p k j → am_mul Q e o p j l →
      (∀ c q, am_mul Q e o p b c → am_mul Q e o p c q → Within Q e o q n) →
      BKAt Q e o F n p y → BKAt Q e o (BKStride Q e o F p) n p z →
      BEBox Q e o j r n y ∧ BEBox Q e o l r n z := by
  obtain ⟨a,ha,all⟩ := bmv_near w data hk hr old
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,ac⟩ := plus a e
  obtain ⟨d,cd⟩ := plus c e
  obtain ⟨b,db⟩ := plus d e
  have hc := rc_succ ha ac
  have hd := rc_succ hc cd
  have hb := rc_succ hd db
  refine ⟨b,hb,?_⟩
  intro p n j l y z hp hn nn pk pj late first last
  obtain ⟨A,hA,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨C,_,pc⟩ := cd_mul w hp.1 hc
  obtain ⟨E,_,pd⟩ := cd_mul w hp.1 hd
  obtain ⟨B,hB,pb⟩ := cd_mul w hp.1 hb
  have pe := am_one_right w (cd_axis w hp.1)
  have ab := within_trans w ⟨e,count_one w,ac⟩
    (within_trans w ⟨e,count_one w,cd⟩ ⟨e,count_one w,db⟩)
  constructor
  · obtain ⟨q,_,pq⟩ := cd_mul w hp.1 hB
    have Bq := be_mono w hB (be_pos w hp.1 hp.2.1) (am_one_right w (cd_axis w hB))
      (aq_comm w pq (cd_axis w hB))
    exact all p n j y hp hn nn pk (fun _ pu => within_trans w (be_mono w hp.1 ab pu pb)
      (within_trans w Bq (late B q pb pq))) first
  refine be_stride w (bk_stride w data hp.1 hp.2.1) hp.1 hp.2.1
    (count_mul w hp.1 hk pk) hr pj hn nn ?_ last
  intro i u hi near read
  obtain ⟨Ai,ni⟩ := bmv_near_back w hp hA hp.1 hp.2.1
    (ag_distrib w ac pa pe pc) (ag_distrib w cd pc pe pd) (ag_distrib w db pd pe pb)
    (fun q pq => late B q pb pq) hi near
  refine all p i j u hp hi ni pk ?_ read
  intro t pt
  exact within_trans w (be_mono w hp.1 (bo_inside w) pt pa) Ai

#print axioms bmv_near_back
#print axioms bmv_near
#print axioms bmv_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
