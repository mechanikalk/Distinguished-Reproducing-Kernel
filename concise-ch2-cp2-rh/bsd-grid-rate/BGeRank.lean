import BGeJoint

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

/-- A test for independence at j=i+1 using the leading contribution of
    one prime to that same pass. The span exclusions in the trial remain. -/
theorem bge_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (nh : ¬ SameRow Q h o) (ij : IntrinsicSum Q i e j) :
    BUIndependent Q e o A B j ↔
      ∃ C F r p v u c, BCeTrial Q e o A B j C F ∧ rc_count Q e o r ∧
        Box Q e o A r ∧ Box Q e o B r ∧ (∀ x y, F x y → BCeIn Q e o r x y) ∧
        CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BCeWide Q e o r p ∧
        BGeTerms Q e o A B p i j F v u c ∧ BGeRead Q e o (BFsInside Q e o p) G v u := by
  constructor
  · rintro ⟨C,chain⟩
    obtain ⟨F,pick⟩ := bv_pick chain
    obtain ⟨r,hr,ar,br,inside⟩ := bce_cover w hA hB (bex_list (bv_forget w pick).2.1)
    have trial := bce_trial pick
    obtain ⟨p,hp,ph,wide⟩ := bce_prime w ((bu_mask w hA hB).2 h mask).1 nh hr
    have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
    obtain ⟨v,u,c,terms⟩ := bge_terms w hr ar br hp wide (bce_list trial inside) hi ij
    have pair := bge_joint w hA hB mask path ij hr ar br hp ph wide trial inside terms
    exact ⟨C,F,r,p,v,u,c,trial,hr,ar,br,inside,hp,ph,wide,terms,pair.1.mp pick⟩
  rintro ⟨C,F,r,p,v,u,c,trial,hr,ar,br,inside,hp,ph,wide,terms,rate⟩
  have pair := bge_joint w hA hB mask path ij hr ar br hp ph wide trial inside terms
  exact ⟨C,(bv_forget w (pair.1.mpr rate)).1⟩

#print axioms bge_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
