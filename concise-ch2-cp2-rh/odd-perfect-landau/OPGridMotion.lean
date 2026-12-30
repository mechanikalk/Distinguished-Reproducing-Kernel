import OPGridPrime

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

variable {K L : X → X → X → Prop}

/-- The one image at a first encounter misses every nonzero row in
    the scaled scan. Both readings of that motion test the cofactor. -/
theorem op_grid_motion (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i) :
    ∀ g b, rc_count Q e o g → (¬ SameRow Q g o) → rc_count Q e o b → (¬ SameRow Q b o) →
    ∃ f r z, IntrinsicSum Q g g f ∧ IntrinsicSum Q b b r ∧ rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
    ∀ k, rc_count Q e o k → Within Q e o z k →
      ∃ j x a n p q u v y A B, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ Within Q e o j k ∧
        am_mul Q e o f j x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
        OPColumnReturn Q e i x n ∧ (¬ SameRow Q n o) ∧ OPFirstRow Q e o i x p ∧
        CountPrime Q e o p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
        am_mul Q e o f k u ∧ am_mul Q e o r u v ∧ Smaller Q e o v p ∧
        am_mul Q e o r q y ∧ Within Q e o y x ∧ pmv_pair Q A B ∧ A e p ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
        RowMoved Q (rc_count Q e o) A n ∧
        (∀ c, rc_count Q e o c → (¬ SameRow Q c o) → Within Q e o c v →
          ¬ RowMoved Q (rc_count Q e o) A c) ∧
        (OPCompactMark Q K x p A ↔ SameRow Q q e) ∧ (OPPartnerMark Q e o L x A ↔ SameRow Q q e) := by
  intro g b hg ng hb nb
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  obtain ⟨F,hF,dg⟩ := cd_mul w hd hg
  obtain ⟨r,hr,db⟩ := cd_mul w hd hb
  have nr := aq_live w db nd nb
  have dr : CountDvd Q e o d r := ⟨b,hb,db⟩
  obtain ⟨z,hz,nz,scan⟩ := op_grid_prime w two three four hg ng dg hr nr dr
  refine ⟨F,r,z,(ri_double w two).mp dg,(ri_double w two).mp db,hz,nz,?_⟩
  intro k hk low
  obtain ⟨j,x,a,n,p,u,v,hj,nj,jk,fj,xx,ae,hp,⟨q,hq,pq⟩,fk,ru,vp⟩ := scan k hk low
  have hx := count_mul w hF hj fj
  have nx := aq_live w fj (aq_live w dg nd ng) nj
  have hn := count_mul w hx hx xx
  have nn := roc_live w hn ae
  obtain ⟨s,hs,rx⟩ := cd_mul w hr hx
  obtain ⟨m,_,ss⟩ := cd_mul w hs hs
  obtain ⟨y,_,rq⟩ := cd_mul w hr hq
  have sp := op_limit_strict w hs hp.1 (op_within_mul w hr (op_within_mul w hF jk fj fk) rx ru) vp
  have xp := op_limit_strict w hx hp.1 (op_wide_size w two hr nr dr hx nx xx ae rx ss).1 sp
  have dx := cd_trans w (show CountDvd Q e o d F from ⟨g,hg,dg⟩) (show CountDvd Q e o F x from ⟨j,hj,fj⟩)
  have first := (op_first_row_test w hi two hx dx xx ae).mpr ⟨hp,xp,q,hq,pq⟩
  obtain ⟨A,B,pair,ep,imm,_,_⟩ := id first
  obtain ⟨compact,partner⟩ := op_dual_test w kr lr hi x p A B hx hp.1 pair ep
  have ret : OPColumnReturn Q e i x p ↔ SameRow Q q e := by
    constructor
    · intro back
      have prime := (count_image_prime w (rc_succ hn ae) nn).mpr
        ((op_first_row_whole w hi hx xx ae first).mp back)
      exact (prime.2.2.2 p q hp.1 hq pq).resolve_left hp.2.2.1
    intro qe
    exact (op_column_return w hi hx xx ae p).mpr
      (am_congr w pq (am_one_right w (cd_axis w hp.1)) am_refl qe)
  refine ⟨j,x,a,n,p,q,u,v,y,A,B,hj,nj,jk,fj,xx,ae,(op_column_return w hi hx xx ae n).mpr am_refl,
    nn,first,hp,hq,pq,fk,ru,vp,rq,op_wide_ratio w hx nx xx ae hr rx sp hq pq rq,pair,ep,imm,
    (count_image_action w pair ep n).mpr ⟨q,hq,pq⟩,?_,compact.trans ret,partner.trans ret⟩
  intro c _ nc cv hit
  exact read_no_back w vp (within_trans w
    (divisor_within w hp.1 nc ((count_image_action w pair ep c).mp hit)) cv)

#print axioms op_grid_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
