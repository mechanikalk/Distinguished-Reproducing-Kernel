import BMoHigh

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

/-- At spacing m the charge for a positive majorant x is m^l x^k.
    We retain a majorant only for the requested sign. -/
def BMoCharge (Q : X → X → Prop) (e o l k m x a : X) : Prop :=
  ∃ y u p z, rc_count Q e o y ∧ Within Q e o x y ∧ rpow_at Q e o m l u ∧
    rpow_at Q e o y k p ∧ am_mul Q e o u p z ∧ Within Q e o z a

/-- If v^k ≤ c q^(l+k) and m q ≤ n, then
    m^l (m v)^k ≤ c n^(l+k). No root operation is needed. -/
theorem bmo_scale (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (hk : rc_count Q e o k) (sum : IntrinsicSum Q l k b)
    (hc : rc_count Q e o c) (hm : rc_count Q e o m) (hq : rc_count Q e o q)
    (hn : rc_count Q e o n) (mq : am_mul Q e o m q d) (dn : Within Q e o d n)
    (qp : rpow_at Q e o q b p) (cp : am_mul Q e o c p z)
    (nt : rpow_at Q e o n b t) (ct : am_mul Q e o c t a)
    (hv : rc_count Q e o v) (vu : rpow_at Q e o v k u) (uz : Within Q e o u z)
    (my : am_mul Q e o m v y) (xy : Within Q e o x y) :
    BMoCharge Q e o l k m x a := by
  obtain ⟨i,mi,hi⟩ := bmo_pow w hm hl
  obtain ⟨j,mj,hj⟩ := bmo_pow w hm hk
  obtain ⟨s,hs,ij⟩ := cd_mul w hi hj
  obtain ⟨r,hr,ju⟩ := cd_mul w hj (bmo_count w hv vu)
  obtain ⟨g,_,ir⟩ := cd_mul w hi hr
  obtain ⟨f,hf,sp⟩ := cd_mul w hs (bmo_count w hq qp)
  obtain ⟨h,_,cf⟩ := cd_mul w hc hf
  have df := (rpow_product w mq (rpow_add w mi mj sum ij) qp).mpr sp
  exact ⟨y,i,r,g,count_mul w hm hv my,xy,mi,(rpow_product w my mj vu).mpr ju,ir,
    within_trans w (be_mono w hs uz (am_compose w ij ju ir) (packet_commute w cp sp cf))
      (be_mono w hc (bmo_mono w (count_mul w hm hq mq) hn dn df nt) cf ct)⟩

/-- Interpolate before comparing powers. A violation at either endpoint
    is kept with its actual index and its sign. -/
theorem bmo_at (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hj : Whole Q e o j) (hc : rc_count Q e o c)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k) (sum : IntrinsicSum Q l k b)
    (hr : rc_count Q e o r) (hn : rc_count Q e o n)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (rm : Within Q e o r m)
    (read : BKAt Q e o F n m v) (jv : am_mul Q e o j v x)
    (np : rpow_at Q e o n b p) (cp : am_mul Q e o c p h) :
    BMoHigh Q e o F r n j c k b ∨ BMoCharge Q e o l k m x h := by
  obtain ⟨i,q,d,s,t,A,B,a,b',_,hi,iq,⟨hq,hd,_,z,mq,zd⟩,de,hs,st,old,cur,_,_,_,sa,tb,ab⟩ :=
    bk_interpolate w data hm nm hn read
  have ht := rc_succ hd de
  have le : Within Q e o i q := by
    rcases iq with ⟨io,qo⟩|ie
    · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans io (am_rev qo))⟩
    exact ⟨e,count_one w,ie⟩
  have hk := rc_succ hl lk
  have hb := count_add w hl hk sum
  obtain ⟨f',_,ri⟩ := cd_mul w hr hi
  obtain ⟨g,_,rq⟩ := cd_mul w hr hq
  have gn := within_trans w (be_mono w hq rm (aq_comm w rq (cd_axis w hq))
    (aq_comm w mq (cd_axis w hq))) ⟨d,hd,zd⟩
  have fn := within_trans w (be_mono w hr le ri rq) gn
  have aj := am_star_axis w (whole_real w hj)
  obtain ⟨A',jA,_⟩ := am_total w aj A
  obtain ⟨B',jB,_⟩ := am_total w aj B
  obtain ⟨P',qP,hP⟩ := bmo_pow w hq hb
  obtain ⟨Z',_,cP⟩ := cd_mul w hc hP
  rcases bmo_endpoint w data hj hc hl lk hb hi hq le ri fn old jA qP cP with high|left
  · exact .inl high
  rcases bmo_endpoint w data hj hc hl lk hb hq hq (bo_inside w) rq gn cur jB qP cP with high|right
  · exact .inl high
  obtain ⟨y,L',hy,Ay,By,yl,lZ⟩ := bmo_max w left right
  obtain ⟨a',ja,_⟩ := am_total w aj a
  obtain ⟨b'',jb,_⟩ := am_total w aj b'
  obtain ⟨s',_,sy⟩ := cd_mul w hs hy
  obtain ⟨t',_,ty⟩ := cd_mul w ht hy
  obtain ⟨m',_,my⟩ := cd_mul w hm hy
  have aa := be_mono w hs Ay (packet_commute w jA sa ja) sy
  have bb := be_mono w ht By (packet_commute w jB tb jb) ty
  exact .inr (bmo_scale w hl hk sum hc hm hq hn mq ⟨d,hd,zd⟩ qP cP np cp hy yl lZ my
    (bds_harmonic_add w aa bb (ag_distrib w ab ja jb jv)
      (ad_right w (an_group w) st sy ty my)))

#print axioms BMoCharge
#print axioms bmo_scale
#print axioms bmo_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
