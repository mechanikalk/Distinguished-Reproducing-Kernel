import BPgSparsePick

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

/-- A bound at twice the requested scale on one period controls every
    endpoint from then on by rounding it up to a complete period. -/
theorem bpg_sparse_period (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hk : rc_count Q e o k) (kk : IntrinsicSum Q k k j)
    (small : ∀ x c, BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t x →
      am_mul Q e o j x c → Within Q e o c t) :
    ∀ n u v, rc_count Q e o n → Within Q e o t n →
        BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o n u →
        am_mul Q e o k u v → Within Q e o v n := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hj := count_add w hk hk kk
  intro n u v hn tn read ku
  obtain ⟨q,s,hq,hs,⟨d,hd,_,sd⟩,z,tq,zs⟩ := residue_exists w hn ht nt
  obtain ⟨i,qi⟩ := plus q e
  have hi := rc_succ hq qi
  obtain ⟨m,hm,it⟩ := cd_mul w hi ht
  have zt := ad_right w grp qi (aq_comm w tq (cd_axis w hq)) am_one_left it
  have nm : Within Q e o n m := ⟨d,hd,defect_assoc w zs sd zt⟩
  obtain ⟨l,nn⟩ := plus n n
  have ml := bds_harmonic_add w ⟨s,hs,zs⟩ tn zt nn
  have data := bsp_rough_data w (ba_ones w) ht nt
  obtain ⟨x,base⟩ := bo_exists w data (rc_null am_refl) ht
  obtain ⟨y,full⟩ := bo_exists w data (rc_null am_refl) hm
  obtain ⟨hu,uy⟩ := bds_mono w ht nt hn hm nm read full
  have ix := bds_period w ht nt hi it base full
  obtain ⟨c,jx,_⟩ := am_total w (cd_axis w hj) x
  obtain ⟨p,ic,_⟩ := am_total w (cd_axis w hi) c
  have pm := be_mono w hi (small x c base jx) ic it
  obtain ⟨h,_,ju⟩ := cd_mul w hj hu
  have hp := be_mono w hj uy ju (packet_commute w ix jx ic)
  obtain ⟨two,ee⟩ := plus e e
  exact be_order w (rc_succ (count_one w) ee) (ri_two_live w ee) (count_mul w hk hu ku) hn
    ((ri_double w ee).mpr (ad_right w grp kk ku ku ju)) ((ri_double w ee).mpr nn)
    (within_trans w hp (within_trans w pm ml))

/-- Outside any prescribed prime support, choose a period for which
    at most half of every sufficiently long prefix survives. -/
theorem bpg_sparse (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (two : IntrinsicSum Q e e k) :
    ∃ b u, rc_count Q e o b ∧ rc_count Q e o u ∧ ¬ SameRow Q u o ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p u → ¬ CountDvd Q e o p t) ∧
      ∀ n x y, rc_count Q e o n → Within Q e o b n →
        BOScan Q e o (BSpRough Q e o u (BAOnes Q e)) o n x →
        am_mul Q e o k x y → Within Q e o y n := by
  have hk := rc_succ (count_one w) two
  obtain ⟨p,kk⟩ := (an_group w).reversible.toProbeSum.total k k
  have hp := count_add w hk hk kk
  obtain ⟨j,hj,pt⟩ := cd_mul w hp ht
  obtain ⟨c,hc,save⟩ := bds_density w hj
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hc
  obtain ⟨n,hn,lt⟩ := cd_mul w hl ht
  have nn := aq_live w lt nl nt
  obtain ⟨u,scan⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hn nn) (rc_null am_refl) hn
  have hu := (bds_mono w hn nn hn hn (bo_inside w) scan scan).1
  obtain ⟨v,_,ju⟩ := cd_mul w hj hu
  have bound := save n u v hn nn
    (fun i hi ni le => cd_trans w (cover i hi ni le) ⟨t,ht,lt⟩) scan ju
  obtain ⟨d,a,hd,nd,base,clean,_,hit⟩ := bpg_sparse_pick w ht nt hl nl n u lt scan
  have ha := (bds_mono w hd nd hd hd (bo_inside w) base base).1
  refine ⟨d,d,hd,hd,nd,clean,bpg_sparse_period w hd nd hk kk ?_⟩
  intro x y read px
  have xa := bk_same w (bsp_rough_data w (ba_ones w) hd nd) read base
  exact bk_upper w (bop_shrink w hl nl ht nt hp hd hu (.inl ha)
    lt pt ju bound hit (am_move w px am_refl xa am_refl))

#print axioms bpg_sparse_period
#print axioms bpg_sparse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
