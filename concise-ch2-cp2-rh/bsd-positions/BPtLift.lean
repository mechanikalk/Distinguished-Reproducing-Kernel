import BPtMark
import BPtPole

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

/-- One lower cell at a sufficiently large prime suffices for
    a fixed rational candidate. Squaring is unchanged by taking
    the opposite ordinate. -/
theorem bpt_lift (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hx : ZRational Q e o x) (hy : ZRational Q e o y) (yz : IntrinsicSum Q y z o) :
    BVOutside Q e o (fun p => ∀ c a n d q,
      BPtMark Q e o A B h F G x y z c p a n d q → BUPoint Q e o A B x y) := by
  obtain ⟨v,err,l,u,hl,nl,hu,lv⟩ := bu_clear w hA hB hx hy
  have bound : ∃ b, rc_count Q e o b ∧ Box Q e o u b := by
    rcases hu with pos|⟨b,hb,bu⟩
    · exact ⟨u,pos,be_self w pos⟩
    exact ⟨b,hb,b,hb,bo_inside w,.inr bu⟩
  obtain ⟨b,hb,box⟩ := bound
  obtain ⟨m,hm,nm,all⟩ := count_common_multiple w hb
  refine bv_map (bv_keep hm nm) ?_
  rintro p hp miss c a n d q ⟨⟨_,_,_,_,_,_,_,_,_,_,_,left,_⟩,t,nt,pick⟩
  have small := (bds_bound w (.inl hp.1) hb).resolve_right
    (fun pb => miss (all p hp.1 hp.2.1 pb))
  obtain ⟨_,_,_,_,_,i,_,_,_,_,_,_,_,ni,_,seen,_⟩ := left
  have ti := (an_group w).single nt ni
  have hit := seen.2.2.2.1
  obtain ⟨r,s,j,k,g,cube,ax,rs,jB,yy,gv⟩ := id err
  have vo : SameRow Q v o := by
    rcases pick with ⟨cell,_⟩|⟨cell,_⟩
    · have other : BUError Q e o A B x z v := ⟨r,s,j,k,g,cube,ax,rs,jB,bs_neg_sq w yy yz,gv⟩
      exact bgd_lift w hA hB hp (bv_cell_move w cell am_refl am_refl ti) hit other hl nl lv box small
    exact bgd_lift w hA hB hp (bv_cell_move w cell am_refl am_refl ti) hit err hl nl lv box small
  exact ⟨hx,hy,r,s,j,k,g,cube,ax,rs,jB,yy,(ag_rows w am_refl vo am_refl).mp gv⟩

/-- The comparison forces a genuine point with a pole at two.
    No point or denominator condition is imposed on the candidate. -/
theorem bpt_recover (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (seen : BPtSeen Q e o A B h j F G x y) :
    BUPoint Q e o A B x y ∧ BPoAt Q e o j j x := by
  obtain ⟨hx,hy,z,k,yz,_,_,all⟩ := seen
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  obtain ⟨p,_,_,_,⟨c,a,n,d,q,_,_,mark,_⟩,lift⟩ :=
    bv_witness w (bv_join w (all o (zr_whole w ho) (bpo_whole w prime ho) o (rc_null am_refl))
      (bpt_lift w hA hB hx hy yz))
  have pt := lift c a n d q mark
  obtain ⟨v,zv⟩ := (an_group w).reversible.onto z y
  have rv := zr_sub w hy (zr_neg w hy yz) zv
  refine ⟨pt,(bpt_pole w two prime hA hB pt yz zv).mpr ?_⟩
  intro clear
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,other,_,_,miss⟩ :=
    bv_witness w (all v rv clear o (rc_null am_refl))
  exact miss (bpt_residue w yz zv other)

#print axioms bpt_lift
#print axioms bpt_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
