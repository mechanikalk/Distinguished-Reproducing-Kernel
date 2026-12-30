import BCvPowers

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

/-- The first live power has a saving even at depth zero. -/
theorem bcv_local (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BVOutside Q e o (fun p => ∃ b y z r u v, BSlFirst Q e o G p b y ∧
      rc_count Q e o z ∧ Box Q e o y z ∧ rc_count Q e o r ∧ IntrinsicSum Q r e p ∧
      am_mul Q e o p z u ∧ am_mul Q e o b r v ∧ Within Q e o u v) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have room := bcv_powers w hA hB mask nh path
  have live := bsl_first w hA hB mask nh path
  refine bv_map (bv_join w (bv_keep hh nh) (bv_join w room live)) ?_
  rintro p hp ⟨keep,⟨_,r,hr,rp,box⟩,b,y,first⟩
  rcases first.2.2 with eq|⟨pp,neg,x,px,xo⟩
  · have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
    obtain ⟨x,px⟩ := data.1 p hp.1 hp.2.1
    have xy := data.2.2 p b x y hp.1 hp.2.1 (am_rev eq) px first.1
    obtain ⟨u,_,pr⟩ := cd_mul w hp.1 hr
    exact ⟨b,y,r,r,u,u,first,hr,bo_box w xy (box x px),hr,rp,pr,
      am_move w pr (am_rev eq) am_refl am_refl,bo_inside w⟩
  have box := bop_square w hA hB hh path hp keep pp px xo first.1 neg
  have nr := fun ro => hp.2.2.1 (am_rev ((rc_add_zero w ro).mp (an_swap w rp)))
  have hb := count_mul w hp.1 hp.1 pp
  obtain ⟨v,_,br⟩ := cd_mul w hb hr
  have bv := be_mono w hb (be_pos w hr nr) (am_one_right w (cd_axis w hb)) br
  exact ⟨b,y,p,r,b,v,first,hp.1,box,hr,rp,pp,br,bv⟩

/-- The original active spacings now exist at all depths. -/
theorem bcv_slice (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BOpSlice Q e o (BUCoeff Q e o A B h) G i := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB hh path
  obtain ⟨b,hb,nb,rule⟩ := bcv_local w hA hB mask nh path
  obtain ⟨k,hk,nk,linear⟩ := bcv_linear w hA hB mask nh path
  intro m t r hm nm ht nt hr
  obtain ⟨s,hs,bt⟩ := cd_mul w hb ht
  obtain ⟨l,hl,mk⟩ := cd_mul w hm hk
  obtain ⟨d,a,hd,nd,da,na,clean,rd,small⟩ :=
    bop_choose w data one fac hs (aq_live w bt nb nt)
      (fun p hp miss => rule p hp (fun pb => miss (cd_trans w pb ⟨t,ht,bt⟩)))
      hl (aq_live w mk nm nk) hr
  have active := bsl_active w hA hB mask path hd nd da na
  refine ⟨d,a,active,rd,?_,?_,(bmo_slice w active hd nd (cd_self w hd)).2⟩
  · exact fun p hp pd pt =>
      clean p hp pd (cd_trans w pt ⟨b,hb,aq_comm w bt (cd_axis w ht)⟩)
  intro q j x y hq nq skip dq jx mx
  obtain ⟨c,qc⟩ := data.1 q hq nq
  have ac := bsl_product w data one fac hd nd hq nq skip dq da qc jx
  exact bop_spread w hm hk hd hq (data.2.1 d a hd nd da) mk dq ac mx small
    (fun _ kq => linear q c _ hq nq qc kq)

#print axioms bcv_local
#print axioms bcv_slice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
