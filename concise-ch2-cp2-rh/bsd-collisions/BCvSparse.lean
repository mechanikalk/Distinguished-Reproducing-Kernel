import BCvSparsePeriod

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


/-- An arbitrarily sparse test on prime directions outside any
    prescribed support. Pay for h in the initial density bound.
    Rounding up to the next full reduced period costs a factor two. -/
theorem bcv_sparse (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) :
    ∃ t b, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BSpAvoid Q e o h t ∧ rc_count Q e o b ∧
      ∀ n u v, rc_count Q e o n → Within Q e o b n →
        BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o n u →
        am_mul Q e o k u v → Within Q e o v n := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨j,kk⟩ := plus k k
  have hj := count_add w hk hk kk
  obtain ⟨l,hl,jh⟩ := cd_mul w hj hh
  obtain ⟨b,hb,save⟩ := bds_density w hl
  obtain ⟨t,ht,nt,cover⟩ := count_common_multiple w hb
  obtain ⟨g,hg,th⟩ := cd_mul w ht hh
  have ng := aq_live w th nt nh
  obtain ⟨a,scan⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hg ng) (rc_null am_refl) hg
  have ha := (bds_mono w hg ng hg hg (bo_inside w) scan scan).1
  obtain ⟨r,_,la⟩ := cd_mul w hl ha
  have bound := save g a r hg ng
    (fun i hi ni ib => cd_trans w (cover i hi ni ib) ⟨h,hh,th⟩) scan la
  obtain ⟨d,x,hd,nd,clean,_,base,hit⟩ := bcv_sparse_period w hh nh ht nt g a th scan
  have hx := (bds_mono w hd nd hd hd (bo_inside w) base base).1
  obtain ⟨c,_,jx⟩ := cd_mul w hj hx
  have cd := bk_upper w (bop_shrink w ht nt hh nh hj hd ha (.inl hx) th jh la bound hit jx)
  refine ⟨d,d,hd,nd,clean,hd,?_⟩
  intro n u v hn dn read ku
  obtain ⟨q,s,hq,hs,⟨z,hz,_,sz⟩,y,dq,ys⟩ := residue_exists w hn hd nd
  obtain ⟨i,qi⟩ := plus q e
  have hi := rc_succ hq qi
  obtain ⟨m,hm,id'⟩ := cd_mul w hi hd
  have yd := ad_right w grp qi (aq_comm w dq (cd_axis w hq)) am_one_left id'
  have nm : Within Q e o n m := ⟨z,hz,defect_assoc w ys sz yd⟩
  obtain ⟨l',nn⟩ := plus n n
  have ml := bds_harmonic_add w ⟨s,hs,ys⟩ dn yd nn
  obtain ⟨y',full⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hd nd) (rc_null am_refl) hm
  obtain ⟨hu,uy⟩ := bds_mono w hd nd hn hm nm read full
  have ix := bds_period w hd nd hi id' base full
  obtain ⟨p,ic,_⟩ := am_total w (cd_axis w hi) c
  have pm := be_mono w hi cd ic id'
  obtain ⟨u',_,ju⟩ := cd_mul w hj hu
  have up := be_mono w hj uy ju (packet_commute w ix jx ic)
  obtain ⟨two,ee⟩ := plus e e
  exact be_order w (rc_succ (count_one w) ee) (ri_two_live w ee) (count_mul w hk hu ku) hn
    ((ri_double w ee).mpr (ad_right w grp kk ku ku ju)) ((ri_double w ee).mpr nn)
    (within_trans w up (within_trans w pm ml))

#print axioms bcv_sparse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
