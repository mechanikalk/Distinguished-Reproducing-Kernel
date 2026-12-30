import BYfHigh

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Interpolate across the actual two endpoints of a spacing.
    Unless one is high, its weighted contribution is at most c p n. -/
theorem byf_at (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (hc : rc_count Q e o c) (hr : rc_count Q e o r)
    (two : IntrinsicSum Q e e δ) (pow : rpow_at Q e o δ ι p)
    (jl : IntrinsicSum Q ι δ φ) (lu : IntrinsicSum Q φ e υ)
    (pp : IntrinsicSum Q p p β) (lk : am_mul Q e o φ k ξ)
    (ug' : am_mul Q e o υ ξ θ) (cp : am_mul Q e o c p η)
    (hn : rc_count Q e o n) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (rm : Within Q e o r m)
    (mp : am_mul Q e o m p α) (an' : Within Q e o α n)
    (mb : am_mul Q e o m β γ) (ng : Within Q e o n γ)
    (read : BKAt Q e o F n m v)
    (kv : am_mul Q e o θ v x) (cn : am_mul Q e o η n y) :
    BYfHigh Q e o F r n k c ∨ Within Q e o x y := by
  obtain ⟨i,q,d,s,t,A,B,a,b,_,hi,iq,⟨hq,hd,dm,z,mq,zd⟩,de,hs,st,old,cur,_,_,_,sa,tb,ab⟩ :=
    bk_interpolate w data hm nm hn read
  have hd' := rc_succ (count_one w) two
  have hp := bmo_count w hd' pow
  have hl := count_add w (rpow_count pow) hd' jl
  have hk' := whole_mul w (.inl (rc_succ hl lu)) (whole_mul w (.inl hl) hk lk) ug'
  have hc' := count_mul w hc hp cp
  have pq := byf_floor w hm hp mp an' ⟨hq,hd,dm,z,mq,zd⟩
  have qb := be_order w hm nm hq (count_add w hp hp pp) mq mb
    (within_trans w ⟨d,hd,zd⟩ ng)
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
  have endpt : ∀ a b v x y, rc_count Q e o a → am_mul Q e o r a b → Within Q e o b n →
      Within Q e o a β → (∃ q, IntrinsicSum Q a e q ∧ Within Q e o p q) →
      BOTotal Q e o F a v → am_mul Q e o θ v x → am_mul Q e o η a y →
      BYfHigh Q e o F r n k c ∨ Within Q e o x y := by
    intro a b v x y ha ra bn ab aq tot tv ea
    rcases bds_bound w (whole_mul w hk' (bo_signed w (bo_sum_data w data) tot) tv)
      (count_mul w hc' ha ea) with high|ok
    · refine .inl ⟨a,b,v,_,_,_,_,_,_,_,_,_,x,y,ha,?_,ra,bn,tot,two,pow,jl,lu,pp,ab,aq,lk,ug',cp,tv,ea,high⟩
      intro ao
      have xo := (am_zero w tv).mpr (.inr (bk_empty w ao tot))
      have yo := (am_zero w ea).mpr (.inr ao)
      exact read_no_back w high ⟨o,rc_null am_refl,
        (rc_add_zero w am_refl).mpr (am_trans xo (am_rev yo))⟩
    exact .inr ok
  have ak := am_star_axis w (whole_real w hk')
  obtain ⟨u,kA,_⟩ := am_total w ak A
  obtain ⟨p',kB,_⟩ := am_total w ak B
  obtain ⟨g,_,ci⟩ := cd_mul w hc' hi
  obtain ⟨h,hh,cq⟩ := cd_mul w hc' hq
  rcases endpt _ _ _ _ _ hi ri jn (within_trans w le qb) (by
      rcases iq with ⟨io,qo⟩|ie
      · exact (bmo_live w (ri_two_live w two) pow (count_bound_antisymm w
          (within_trans w pq ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr qo⟩) ⟨p,hp,((an_group w).reversible.toProbeSum.zero (ra_origin w) p).1⟩)).elim
      exact ⟨q,ie,pq⟩) old kA ci with high|ug
  · exact .inl high
  obtain ⟨q',qq⟩ := (an_group w).reversible.toProbeSum.total q e
  rcases endpt _ _ _ _ _ hq rq ln qb ⟨q',qq,within_trans w pq ⟨e,count_one w,qq⟩⟩ cur kB cq with high|ph
  · exact .inl high
  obtain ⟨U₀,ka,_⟩ := am_total w ak a
  obtain ⟨V₀,kb,_⟩ := am_total w ak b
  obtain ⟨S,_,sh⟩ := cd_mul w hs hh
  obtain ⟨T,_,th⟩ := cd_mul w ht hh
  obtain ⟨Z,_,mh⟩ := cd_mul w hm hh
  have us := be_mono w hs (within_trans w ug (be_mono w hc' le ci cq)) (packet_commute w kA sa ka) sh
  have vt := be_mono w ht ph (packet_commute w kB tb kb) th
  exact .inr (within_trans w (bds_harmonic_add w us vt (ag_distrib w ab ka kb kv)
    (ad_right w (an_group w) st sh th mh)) (be_mono w hc' ⟨d,hd,zd⟩
      (packet_commute w mq cq mh) cn))

#print axioms byf_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
