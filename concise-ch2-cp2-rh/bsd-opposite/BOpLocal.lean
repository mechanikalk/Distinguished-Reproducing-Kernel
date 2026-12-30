import BOpSquare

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

/-- One independent advance leaves room above the signed prime entry.
    The positive number of passes gives room on its opposite side.
    When the prime vanishes the first live square has at least the
    same relative saving. -/
theorem bop_local (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ni : ¬ SameRow Q i o) (more : BUAdvance Q e o A B s) :
    BVOutside Q e o (fun p => ∃ b y z r u v, BSlFirst Q e o G p b y ∧
      rc_count Q e o z ∧ Box Q e o y z ∧ rc_count Q e o r ∧ IntrinsicSum Q r e p ∧
      am_mul Q e o p z u ∧ am_mul Q e o b r v ∧ Within Q e o u v) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w (bu_law w hA hB hh)
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  obtain ⟨hi,data⟩ := bo_layer w src path
  obtain ⟨l,hl,li⟩ := (rc_cases hi).resolve_left ni
  have room := bk_margin w hA hB mask nh (bk_marks w more) (count_one w) path
  have live := bsl_first w hA hB mask nh path
  refine bv_map (bv_join w (bv_keep hh nh) (bv_join w room live)) ?_
  rintro p hp ⟨keep,upper,b,y,first⟩
  obtain ⟨r,hr,rp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  rcases first.2.2 with eq|⟨pp,neg,x,px,xo⟩
  · obtain ⟨a,pa⟩ := src.1 p hp.1 hp.2.1
    obtain ⟨x,px⟩ := data.1 p hp.1 hp.2.1
    have xy := data.2.2 p b x y hp.1 hp.2.1 (am_rev eq) px first.1
    have nx := fun xo => first.2.1 (am_trans (am_rev xy) xo)
    have ai := bo_prime w src one path hp pa px
    have grp := an_group w
    have plus := grp.reversible.toProbeSum.total
    obtain ⟨t,xt⟩ := plus x e
    have xr := be_skip w xt rp (upper x t px xt)
    obtain ⟨v,xv⟩ := grp.reversible.onto x o
    obtain ⟨s,vi⟩ := plus v i
    have av := az_rotate w ai (an_swap w vi) xv
    have sp := bk_upper w (be_neg w av (be_column_box w hA hB hh hp keep pa))
    obtain ⟨q,ve⟩ := plus v e
    have qs : Within Q e o q s := ⟨l,hl,defect_assoc w ve (an_swap w li) vi⟩
    have vr := be_skip w ve rp (within_trans w qs sp)
    have box := bds_box w (data.2.1 p x hp.1 hp.2.1 px) xv xr vr
    obtain ⟨u,_,pr⟩ := cd_mul w hp.1 hr
    exact ⟨p,x,r,r,u,u,⟨px,nx,.inl am_refl⟩,hr,box,hr,rp,pr,pr,bo_inside w⟩
  have box := bop_square w hA hB hh path hp keep pp px xo first.1 neg
  have nr := fun ro => hp.2.2.1 (am_rev ((rc_add_zero w ro).mp (an_swap w rp)))
  have hb := count_mul w hp.1 hp.1 pp
  obtain ⟨v,_,br⟩ := cd_mul w hb hr
  have bv := be_mono w hb (be_pos w hr nr) (am_one_right w (cd_axis w hb)) br
  exact ⟨b,y,p,r,b,v,first,hp.1,box,hr,rp,pp,br,bv⟩

#print axioms bop_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
