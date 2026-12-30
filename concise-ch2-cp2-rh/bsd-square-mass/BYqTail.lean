import BYpModel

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

/-- A square multiple m = c r² brackets any endpoint n ≥ c between
    m and 4m. Use the same representative of four for every endpoint. -/
theorem byq_tail_scale (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hn : rc_count Q e o n) (cn : Within Q e o c n) :
    ∃ r v m l, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
      am_mul Q e o r r v ∧ am_mul Q e o c v m ∧ Within Q e o m n ∧
      am_mul Q e o q m l ∧ Within Q e o n l := by
  have grp := an_group w
  have ne : ¬ SameRow Q p e := fun pe => am_one_live w
    (grp.cancel two (grp.reversible.toProbeSum.zero (ra_origin w) e).2 pe)
  obtain ⟨_,r,v,m,_,l,_,hr,nr,rr,cv,mn,pp,qm,nl⟩ :=
    bgr_scale w (rc_succ (count_one w) two) (ri_two_live w two) ne hc nc hn cn
  exact ⟨r,v,m,l,hr,nr,rr,cv,mn,
    am_move w qm (am_congr w pp four am_refl am_refl) am_refl am_refl,nl⟩

/-- A lower bound r² at each (s r)² gives linear growth of the first
    scan from s² onward. Doubling the same endpoints gives quadratic
    growth of the second scan from 2s² onward. The multipliers are
    fixed at 4s² and 64s² respectively. -/
theorem byq_tail (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (ss : am_mul Q e o s s c)
    (lower : ∀ r u v n y, rc_count Q e o r → ¬ SameRow Q r o →
      am_mul Q e o s r u → am_mul Q e o r r v → am_mul Q e o u u n →
      BOScan Q e o (BSmSize Q e o G) o n y → Within Q e o v y) :
    ∃ d k g, IntrinsicSum Q c c d ∧ rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      rc_count Q e o k ∧ ¬ SameRow Q k o ∧ rc_count Q e o g ∧ ¬ SameRow Q g o ∧
      (∀ n y, rc_count Q e o n → Within Q e o c n →
        BOScan Q e o (BSmSize Q e o G) o n y →
        ∃ z, am_mul Q e o k y z ∧ Within Q e o n z) ∧
      (∀ n y, rc_count Q e o n → Within Q e o d n →
        BOTotal Q e o (BSmSize Q e o G) n y →
        ∃ z t, am_mul Q e o n n z ∧ am_mul Q e o g y t ∧ Within Q e o z t) := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have src := bmag_size_data w data
  have pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o →
      BSmSize Q e o G i a → rc_count Q e o a := fun _ _ _ _ hit => hit.1
  have sums := bo_sum_data w src
  have nonneg : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o →
      BOScan Q e o (BSmSize Q e o G) o i a → rc_count Q e o a :=
    fun _ _ hi _ scan => (bsz_flat_mono w src pos hi hi (bo_inside w) scan scan).1
  have hc := count_mul w hs hs ss
  have nc := aq_live w ss ns ns
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨q,hq,four⟩ := cd_mul w hp hp
  have nq := aq_live w four np np
  obtain ⟨d,cc⟩ := plus c c
  have hd := count_add w hc hc cc
  have nd := aq_live w ((ri_double w two).mpr cc) np nc
  obtain ⟨k,hk,qc⟩ := cd_mul w hq hc
  have nk := aq_live w qc nq nc
  obtain ⟨j,hj,qq⟩ := cd_mul w hq hq
  obtain ⟨g,hg,jk⟩ := cd_mul w hj hk
  refine ⟨d,k,g,cc,hd,nd,hk,nk,hg,aq_live w jk (aq_live w qq nq nq) nk,?_,?_⟩
  · intro n y hn cn scan
    obtain ⟨r,v,m,l,hr,nr,rr,cv,mn,qm,nl⟩ := byq_tail_scale w two four hc nc hn cn
    have hm := count_mul w hc (count_mul w hr hr rr) cv
    obtain ⟨u,_,sr⟩ := cd_mul w hs hr
    obtain ⟨x,first⟩ := bo_exists w src (rc_null am_refl) hm
    have vx := lower r u v m x hr nr sr rr (rr_square_product w ss rr sr cv) first
    have xy := (bsz_flat_mono w src pos hm hn mn first scan).2
    obtain ⟨z,ky,_⟩ := am_total w (cd_axis w hk) y
    exact ⟨z,ky,within_trans w nl (be_mono w hk (within_trans w vx xy)
      (am_compose w qc cv qm) ky)⟩
  intro n y hn dn scan
  obtain ⟨r,v,N,l,hr,nr,rr,dv,Nn,qN,nl⟩ := byq_tail_scale w two four hd nd hn dn
  have hv := count_mul w hr hr rr
  have hN := count_mul w hd hv dv
  obtain ⟨u,_,sr⟩ := cd_mul w hs hr
  obtain ⟨m,hm,cv⟩ := cd_mul w hc hv
  have mm := ad_right w grp cc cv cv dv
  obtain ⟨x,first⟩ := bo_exists w src (rc_null am_refl) hm
  have vx := lower r u v m x hr nr sr rr (rr_square_product w ss rr sr cv) first
  obtain ⟨b,cx,_⟩ := am_total w (cd_axis w hc) x
  obtain ⟨a,total⟩ := bo_exists w sums (rc_null am_refl) hN
  obtain ⟨i,h,NN,ka,ih⟩ := bmd_double w data hc two four qc hm first cx
    (be_mono w hc vx cv cx) mm total
  have ay := (bsz_flat_mono w sums nonneg hN hn Nn total scan).2
  obtain ⟨z,_,nn⟩ := cd_mul w hn hn
  obtain ⟨l₁,_,ji⟩ := cd_mul w hj (count_mul w hN hN NN)
  have bound := be_both w hn (count_mul w hq hN qN) nl nn (rr_square_product w qq NN qN ji)
  obtain ⟨h₁,jh,_⟩ := am_total w (cd_axis w hj) h
  obtain ⟨t,gy,_⟩ := am_total w (cd_axis w hg) y
  exact ⟨z,t,nn,gy,within_trans w bound (within_trans w (be_mono w hj ih ji jh)
    (be_mono w hg ay (am_compose w jk ka jh) gy))⟩

#print axioms byq_tail_scale
#print axioms byq_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
