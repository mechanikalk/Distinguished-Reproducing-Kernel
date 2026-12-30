import BJtReturn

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

/-- Moving the last mark off both ordinates preserves the original
    two deletion indices, their gap and the common signed reading. -/
theorem bqt_move (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e)
    (gap : BPtGap Q e o A B h (BVInsert Q F u v) G c p a n d)
    (col : BSpColumn Q e o A B h i (BVInsert Q F x y) G p)
    (avoid : ¬ BVAt Q e o p y c ∧ ∀ z, IntrinsicSum Q y z o → ¬ BVAt Q e o p z c) :
    BPtGap Q e o A B h (BVInsert Q F x y) G c p a n d := by
  have move : ∀ j k, BOrLoss Q e o A B h (BVInsert Q F u v) G j p a k →
      ¬ BVAt Q e o p y j → BOrLoss Q e o A B h (BVInsert Q F x y) G j p a k := by
    rintro j k ⟨hp,_,_,div,jp,t,_,_,_,_,_,_,_,kt,_,seen,_⟩ miss
    refine bor_loss w data unit hp col kt div jp ⟨seen.2.2.2.1,?_⟩
    intro marked
    rcases (blf_mark w).mp marked with old|cell
    · exact seen.2.2.2.2 ((blf_mark w).mpr (.inl old))
    exact miss (bam_cell w hp cell kt div)
  obtain ⟨hd,r,m,t,b,l,cr,nt,mb,pd,tl,left,right⟩ := gap
  refine ⟨hd,r,m,t,b,l,cr,nt,mb,pd,tl,move c n left avoid.1,move r m right ?_⟩
  intro yr
  have hp := left.1
  have np : BVNull Q e o p p := ⟨e,e,p,count_one w,
    fun hit => bp_odd_one w hp (bhc_signed hit),.inl (count_one w),
    am_one_left,am_one_right w (cd_axis w hp.1)⟩
  obtain ⟨g,pg⟩ := (an_group w).reversible.onto p o
  have op : BVAt Q e o p o p :=
    ⟨g,pg,bv_null_diff w hp np (bv_blank w (bv_equal w hp am_refl)) pg⟩
  obtain ⟨z,yz⟩ := (an_group w).reversible.onto y o
  exact avoid.2 z yz (bv_diff w hp yr op yz (an_swap w cr))

#print axioms bqt_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
