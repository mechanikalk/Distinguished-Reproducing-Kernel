import HWPart

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {U V Y Z N B C : (X × (α → X)) × (X × (α → X))}

/-- All columns scale together at a fixed observed eigenvalue. -/
theorem hw_scale (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N)
    (one : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (two : HMEigen Q e o F R (HMCore Q e o F R N) h Y Z) :
    ∃ a, ¬ SameRow Q a o ∧ ∀ C, HTValid Q e C → HMRead Q e o F a U Y C := by
  obtain ⟨_,_,a,b,c,_,_,_,_,na,_,ab,ac,same,_⟩ := hm_simple w idx seed one two
  have ru := ho_valid one.1.1.1
  have rb : HTValid Q e ((b,U.1.2),(c,U.2.2)) := ⟨am_closed w ab ru.1,am_closed w ac ru.2⟩
  refine ⟨a,na,?_⟩
  intro C rc u v uc yc
  obtain ⟨_,bc⟩ := ht_pair_total w idx rb rc
  exact am_move w (hk_scale w idx ab ac uc bc) am_refl am_refl
    (am_rev (hk_pair_change w idx same yc bc))

/-- The component agrees even as a weighted table, when using any
    other eigenstate at that eigenvalue. -/
theorem hw_exchange (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N)
    (one : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (two : HMEigen Q e o F R (HMCore Q e o F R N) h Y Z)
    (part : HWPart Q e o F N U B) : HWPart Q e o F N Y B := by
  obtain ⟨a,na,scale⟩ := hw_scale w idx seed two one
  obtain ⟨b,test⟩ := part.2.1
  have rn := ho_valid seed
  have ru := ho_valid one.1.1.1
  have ry := ho_valid two.1.1.1
  obtain ⟨_,uu⟩ := ht_pair_total w idx ru ru
  obtain ⟨_,bu⟩ := ht_pair_total w idx part.1 ru
  obtain ⟨c,ba,_⟩ := am_total w (ad_axis w (test _ ru _ _ uu bu)) a
  refine ⟨part.1,⟨c,?_⟩,?_⟩
  · intro C rc x y yc bc
    obtain ⟨_,uc⟩ := ht_pair_total w idx ru rc
    exact am_compose w ba (scale _ rc _ _ yc uc) (test _ rc _ _ uc bc)
  intro x y by' ny
  obtain ⟨_,yb⟩ := ht_pair_total w idx ry part.1
  obtain ⟨_,yn⟩ := ht_pair_total w idx ry rn
  obtain ⟨_,ub⟩ := ht_pair_total w idx ru part.1
  obtain ⟨_,un⟩ := ht_pair_total w idx ru rn
  obtain ⟨_,nu⟩ := ht_pair_total w idx rn ru
  have eq := am_star_congr w (ht_pair_star w idx bu ub) (ht_pair_star w idx nu un)
    (part.2.2 _ _ bu nu)
  exact am_star_congr w (ht_pair_star w idx yb by') (ht_pair_star w idx yn ny)
    ((am_cancel w na (scale _ part.1 _ _ yb ub) (scale _ rn _ _ yn un)).mpr eq)

/-- All components selected by different eigenvalues are orthogonal. -/
theorem hw_orthogonal (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (one : HTEigen Q e o F R h U V) (two : HTEigen Q e o F R g Y Z)
    (diff : ¬ SameRow Q h g) (left : HWPart Q e o F N U B) (right : HWPart Q e o F N Y C)
    (pair : HTPair Q e o F B C x) : SameRow Q x o := by
  have ru := (ht_symmetric w idx one.1).1
  have ry := (ht_symmetric w idx two.1).1
  obtain ⟨a,scale⟩ := left.2.1
  obtain ⟨b,scale'⟩ := right.2.1
  obtain ⟨_,uy⟩ := ht_pair_total w idx ru ry
  obtain ⟨_,by'⟩ := ht_pair_total w idx left.1 ry
  obtain ⟨_,yb⟩ := ht_pair_total w idx ry left.1
  obtain ⟨_,cb⟩ := ht_pair_total w idx right.1 left.1
  have z₁ := (am_zero w (scale _ ry _ _ uy by')).mpr
    (.inr (ht_orthogonal w idx one two diff uy))
  have z₂ := (aq_star_zero w (ht_pair_star w idx by' yb)).mpr z₁
  exact (aq_star_zero w (ht_pair_star w idx cb pair)).mpr
    ((am_zero w (scale' _ left.1 _ _ yb cb)).mpr (.inr z₂))

#print axioms hw_scale
#print axioms hw_exchange
#print axioms hw_orthogonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
