import OPWidePrior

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

/-- Prescribe a row to miss and a scale. The same immediate
    motion gives the first mark. Both selected faces and the
    opposite displacements test exactly one step of return. -/
theorem op_wide_motion (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i) :
    ∀ z b, rc_count Q e o z → (¬ SameRow Q z o) → rc_count Q e o b → (¬ SameRow Q b o) →
      ∃ x a n p q y s t u v' l m A B, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ CountEven Q e o x ∧
        CountDvd Q e o z x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ OPColumnReturn Q e i x n ∧
        OPFirstRow Q e o i x p ∧ CountPrime Q e o p ∧ rc_count Q e o q ∧ am_mul Q e o p q n ∧
        rc_count Q e o y ∧ CountDvd Q e o z y ∧ IntrinsicSum Q s y x ∧ IntrinsicSum Q x y t ∧
        am_mul Q e o b y u ∧ Smaller Q e o u x ∧ CountGCD Q e o s n q ∧ CountCoprime Q e o t n ∧
        OPColumnReturn Q e i y v' ∧ CountGCD Q e o v' n q ∧
        (∀ j r c, rc_count Q e o j → CountEven Q e o j → Smaller Q e o j x →
          OPColumnReturn Q e i j r → rc_count Q e o c → CountDvd Q e o c r →
          CountDvd Q e o c n → CountDvd Q e o c v') ∧
        CountLength Q e o n l ∧ CountLength Q e o q m ∧ IntrinsicSum Q m e l ∧
        (SameRow Q l e ↔ SameRow Q q e) ∧ (SameRow Q l e ↔ SameRow Q y o) ∧
        (SameRow Q l e ↔ ∀ c, rc_count Q e o c → CountDvd Q e o c n →
          (CountDvd Q e o c s ↔ CountDvd Q e o c t)) ∧
        pmv_pair Q A B ∧ A e p ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
        RowMoved Q (rc_count Q e o) A n ∧ (¬ RowMoved Q (rc_count Q e o) A z) ∧
        (OPCompactMark Q K x p A ↔ SameRow Q l e) ∧ (OPPartnerMark Q e o L x A ↔ SameRow Q l e) := by
  intro z b hz nz hb nb
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  have hd := rc_succ (count_one w) two
  obtain ⟨g,hg,dz⟩ := cd_mul w hd hz
  have ng := aq_live w dz (roc_live w (count_one w) two) nz
  obtain ⟨r,hr,gb⟩ := cd_mul w hg hb
  obtain ⟨j,x,a,n,p,q,h,v,hj,nj,gj,xx,ae,hp,hq,pq,rx,hp',bq,vj⟩ :=
    op_wide_input w two three four hz nz dz hb nb gb
  have hx := count_mul w hg hj gj
  have nx := aq_live w gj ng nj
  have dg : CountDvd Q e o d g := ⟨z,hz,dz⟩
  have zg : CountDvd Q e o z g := ⟨d,hd,aq_comm w dz (cd_axis w hz)⟩
  have gx : CountDvd Q e o g x := ⟨j,hj,gj⟩
  have dx := cd_trans w dg gx
  have zx := cd_trans w zg gx
  have dr := cd_trans w dg (show CountDvd Q e o g r from ⟨b,hb,gb⟩)
  have hh := count_mul w hr hx rx
  obtain ⟨u,_,hu⟩ := cd_mul w hh hh
  obtain ⟨xh,twice,_⟩ := op_wide_size w two hr (aq_live w gb ng nb) dr hx nx xx ae rx hu
  obtain ⟨k,xk⟩ := plus x x
  have kp := op_limit_strict w (count_add w hx hx xk) hp.1 (twice k xk) hp'
  obtain ⟨y,s,t',u',hy,gy,hs,ht,sy,xy,bu,ux,yx,left,right,zero⟩ :=
    op_wide_displace w two dx hg ng hj nj gj hb nb xx ae hp hq pq bq vj xk kp
  obtain ⟨l',m,ln,ml,step,eq,agree,marks⟩ :=
    op_wide_agreement w hi hx zx xx ae hp hq pq hs ht left right
  have first := (op_first_row_test w hi two hx dx xx ae).mpr
    ⟨hp,op_limit_strict w hx hp.1 xh hp',q,hq,pq⟩
  obtain ⟨v',prior,gcd,all⟩ := op_wide_prior w hi hx xx ae first hq pq hy
    (show CountEven Q e o y from by
      obtain ⟨k',hk',dk⟩ := cd_trans w dg gy
      exact ⟨k',hk',(ri_double w two).mp dk⟩) yx sy left.2.1
  obtain ⟨A,B,pair,ep,imm,_,_⟩ := id first
  obtain ⟨miss,test⟩ := marks A B pair ep imm
  obtain ⟨compact,partner⟩ := op_dual_test w kr lr hi x p A B hx hp.1 pair ep
  obtain ⟨j',hj',dj⟩ := dx
  exact ⟨x,a,n,p,q,y,s,t',u',v',l',m,A,B,hx,nx,⟨j',hj',(ri_double w two).mp dj⟩,zx,xx,ae,
    (op_column_return w hi hx xx ae n).mpr am_refl,first,hp,hq,pq,hy,cd_trans w zg gy,
    sy,xy,bu,ux,left,right,prior,gcd,all,ln,ml,step,eq,eq.trans zero,agree,pair,ep,imm,
    (count_image_action w pair ep n).mpr ⟨q,hq,pq⟩,miss,compact.trans test,partner.trans test⟩

#print axioms op_wide_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
