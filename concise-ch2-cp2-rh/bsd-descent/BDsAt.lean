import BDsHigh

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The two adjacent endpoints in a stride lie below n/r.
    Bounding them by c q costs at most m c q ≤ c n. -/
theorem bds_at (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (hc : rc_count Q e o c) (hr : rc_count Q e o r)
    (hn : rc_count Q e o n) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (rm : Within Q e o r m) (read : BKAt Q e o F n m v)
    (kv : am_mul Q e o k v x) (cn : am_mul Q e o c n y) :
    BDsHigh Q e o F r n k c ∨ Within Q e o x y := by
  obtain ⟨i,q,d,s,t,A,B,a,b,_,hi,iq,⟨hq,hd,_,z,mq,zd⟩,de,hs,st,old,cur,_,_,_,sa,tb,ab⟩ :=
    bk_interpolate w data hm nm hn read
  have ht := rc_succ hd de
  have le : Within Q e o i q := by
    rcases iq with ⟨io,qo⟩|ie
    · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans io (am_rev qo))⟩
    exact ⟨e,count_one w,ie⟩
  obtain ⟨j,_,ri⟩ := cd_mul w hr hi
  obtain ⟨l,_,rq⟩ := cd_mul w hr hq
  have ln := within_trans w (be_mono w hq rm (aq_comm w rq (cd_axis w hq))
    (aq_comm w mq (cd_axis w hq))) ⟨d,hd,zd⟩
  have jn := within_trans w (be_mono w hr le ri rq) ln
  have ak := am_star_axis w (whole_real w hk)
  obtain ⟨u,kA,_⟩ := am_total w ak A
  obtain ⟨p,kB,_⟩ := am_total w ak B
  obtain ⟨g,_,ci⟩ := cd_mul w hc hi
  obtain ⟨h,hh,cq⟩ := cd_mul w hc hq
  rcases bds_endpoint w data hk hc hi ri jn old kA ci with high|ug
  · exact .inl high
  rcases bds_endpoint w data hk hc hq rq ln cur kB cq with high|ph
  · exact .inl high
  obtain ⟨U,ka,_⟩ := am_total w ak a
  obtain ⟨V,kb,_⟩ := am_total w ak b
  obtain ⟨S,_,sh⟩ := cd_mul w hs hh
  obtain ⟨T,_,th⟩ := cd_mul w ht hh
  obtain ⟨Z,_,mh⟩ := cd_mul w hm hh
  have us := be_mono w hs (within_trans w ug (be_mono w hc le ci cq)) (packet_commute w kA sa ka) sh
  have vt := be_mono w ht ph (packet_commute w kB tb kb) th
  exact .inr (within_trans w (bds_harmonic_add w us vt (ag_distrib w ab ka kb kv)
    (ad_right w (an_group w) st sh th mh)) (be_mono w hc ⟨d,hd,zd⟩
      (packet_commute w mq cq mh) cn))

#print axioms bds_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
