import BObRead
import BObRamp
import BObPivot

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

/-- The same spacing and endpoint give the same weight even
    when the two scans chose different row representatives. -/
theorem bob_spacing (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (nm : SameRow Q n m)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (ij : SameRow Q i j)
    (left : BKAt Q e o F n i x) (right : BKAt Q e o F m j y) :
    SameRow Q x y := by
  have out := bk_at_data w data hm
  obtain ⟨z,mid⟩ := out.1 i hi ni
  have col := bo_sum_data w (bk_stride w data hi ni)
  exact am_trans (bo_prefix w am_refl
    (fun a b u v ha na _ => col.2.2 a b u v ha na) left mid nm)
    (out.2.2 i j z y hi ni ij mid right)

/-- At the next cut, agreement at all earlier indices cancels
    the two initial scans. The remaining products have one common
    nonzero weight, so their original entries agree. -/
theorem bob_recover (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (out : BOData Q e o H) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dr : IntrinsicSum Q d e r) (rs : IntrinsicSum Q r e s) (rs' : am_mul Q e o r s N)
    (hn : rc_count Q e o n) (nN : IntrinsicSum Q n e N)
    (earlier : ∀ i u v, rc_count Q e o i → ¬ SameRow Q i o →
      (∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ IntrinsicSum Q i j d) →
      G i u → H i v → SameRow Q u v)
    (read : G d g) (read' : H d h)
    (eq : ∀ x y, BObRead Q e o G r x → BObRead Q e o H r y → SameRow Q x y) :
    SameRow Q g h := by
  have hr := rc_succ hd dr
  have nr := roc_live w hd dr
  have late := blong_after w hr
  obtain ⟨x,rx⟩ := (bob_read_data w data).1 r hr nr
  obtain ⟨y,ry⟩ := (bob_read_data w out).1 r hr nr
  obtain ⟨m,hm,mN,first⟩ := bob_read w data hr nr rs rs' rx
  obtain ⟨l,hl,lN,second⟩ := bob_read w out hr nr rs rs' ry
  have left := bob_shorten w data hr rs rs' hm mN hd dr first
  have right := bob_shorten w out hr rs rs' hl lN hd dr second
  obtain ⟨a,ha,ad⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨b,u,j,ab,prev,⟨p,k,dp,dk,pk⟩,uj⟩ := blong_peel w ha ad am_refl left
  obtain ⟨c,v,j',ac,prior,⟨q,k',dq,dk',qk⟩,vj⟩ := blong_peel w ha ad am_refl right
  have uv : SameRow Q u v := by
    refine bo_prefix w am_refl ?_ prev prior (am_trans (am_rev ab) ac)
    rintro i t _ _ hi ni ib it ⟨A,U,ia,iu,AU⟩ ⟨B,V,tb,tv,BV⟩
    obtain ⟨C,ic⟩ := out.1 i hi ni
    have before := bl_before w ib ((ag_rows w ab am_refl am_refl).mp ad)
    have AB := am_trans (earlier i A C hi ni before ia ic) (out.2.2 i t C B hi ni it ic tb)
    have UV := bob_spacing w late hl (rc_injective w mN lN am_refl) hi ni it iu tv
    exact am_congr w AU BV AB UV
  have jj := (an_group w).cancel ((ag_rows w uv am_refl am_refl).mp uj) vj (eq x y rx ry)
  have col := bk_at_data w late hn
  obtain ⟨t,dt⟩ := col.1 d hd nd
  have rt := am_star_axis w (whole_real w (col.2.1 d t hd nd dt))
  have kt := bob_spacing w late hn (rc_injective w mN nN am_refl) hd nd am_refl dk dt
  have kt' := bob_spacing w late hn (rc_injective w lN nN am_refl) hd nd am_refl dk' dt
  have gt := am_move w pk (data.2.2 d d p g hd nd am_refl dp read) kt am_refl
  have ht := am_move w qk (out.2.2 d d q h hd nd am_refl dq read') kt' am_refl
  exact (am_cancel w (bob_pivot w hd nd dr rs rs' hn nN dt)
    (aq_comm w gt rt) (aq_comm w ht rt)).mpr jj

#print axioms bob_spacing
#print axioms bob_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
