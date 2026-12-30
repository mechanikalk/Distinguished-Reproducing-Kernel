import BYdBoundScan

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

/-- Exclude primes once at the given depth. The exclusion precedes
    the choice of marks and works for every completed cell scan. -/
theorem byd_bound (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) (hi : rc_count Q e o i) :
    BVOutside Q e o (fun p => ∀ (F : X → X → Prop) c r d a,
      BARead Q e o A B p F c r → IntrinsicSum Q c i d → IntrinsicSum Q d a p →
      Box Q e o a p) := by
  have grp := an_group w
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨j,s,t,hj,_,js,ht,nt,gap⟩ := bmv_gap w hA hB mask nh
  have hs := rc_succ hj js
  obtain ⟨q,hq,si⟩ := cd_mul w hs hi
  refine bv_map (bv_join w (bv_keep ht nt) (bce_after w hq)) ?_
  rintro p hp ⟨pt,l,hl,_,ql⟩
  obtain ⟨keep,save⟩ := gap p hp pt
  obtain ⟨x,px⟩ := (bu_reading w hA hB mask).1.1 p hp.1 hp.2.1
  obtain ⟨_,m,k,u,sq,full,kx⟩ := bcv_trace w hA hB hh hp keep px
  obtain ⟨z,v,y,g,hz,box,zv,sv,jp,yg⟩ := save x px
  obtain ⟨b,xb⟩ := grp.reversible.onto x i
  obtain ⟨a₁,iz⟩ := grp.reversible.toProbeSum.total i z
  have ha := count_add w hi hz iz
  obtain ⟨b₁,_,sa⟩ := cd_mul w hs ha
  obtain ⟨c₁,_,sp⟩ := cd_mul w hs hp.1
  obtain ⟨d₁,_,sz⟩ := cd_mul w hs hz
  have low := within_trans w (be_mono w hs ⟨e,count_one w,zv⟩ sz sv) yg
  have ap := be_order w hs (roc_live w hj js) ha hp.1 sa sp
    (bds_harmonic_add w (show Within Q e o q p from ⟨l,hl,ql⟩) low
      (ag_distrib w iz si sz sa) (an_swap w (ad_right w grp js jp am_one_left sp)))
  have bp := be_extent w ap (bq_box_diff w (be_self w hi) box (an_swap w xb) iz)
  rintro F c r d a ⟨n,pp,scan⟩ ci da
  exact byd_bound_shift w hp.1 (count_add w (count_read_counts w scan).2.1 hi ci)
    (byd_bound_scan w scan full (am_congr w pp sq am_refl am_refl)) ci da kx xb bp

#print axioms byd_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
