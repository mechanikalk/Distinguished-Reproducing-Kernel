import BIcBalance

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

/-- Two actual selections at consecutive depths admit one exclusion.
    Every factor of every product outside it sees both selections.
    The selections may even use different generators. -/
theorem bic_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (gap : BMvGap Q e o A B h d s t) (two : IntrinsicSum Q e e q)
    (ij : IntrinsicSum Q i e j) (first : BVPick Q e o A B i C F)
    (second : BVPick Q e o A B j H' I) :
    ∃ r R S l k G H, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ BMvGap Q e o A B h d s r ∧
      BIcJoint Q e o A B h i r q C F ∧ BIcJoint Q e o A B h j r q H' I ∧
      BCuCorners Q e o A B i C F R ∧ BCuCorners Q e o A B j H' I S ∧
      rpow_at Q e o q i l ∧ rpow_at Q e o q j k ∧
      BORepeat Q e o (BUCoeff Q e o A B h) i G ∧ BORepeat Q e o (BUCoeff Q e o A B h) j H ∧
      (∀ a, rc_count Q e o a → ∃ u, BIcProduct Q e o r a u) ∧
      ∀ a u p, BIcProduct Q e o r a u → CountPrime Q e o p → CountDvd Q e o p u →
        BPySteps Q e o A B h p i C F G ∧ BPySteps Q e o A B h p j H' I H ∧
        (∃ m n c d x y, am_mul Q e o p p m ∧ am_mul Q e o p p n ∧
          CountRead Q e o (BVLeft Q e o A B p R) m c x ∧
          CountRead Q e o (BVLeft Q e o A B p S) n d y ∧ IntrinsicSum Q d l c) ∧
        ∀ v, (BCuTrace Q e o A B l R p v ↔ BCuTrace Q e o A B k S p v) ∧
          (BCuTrace Q e o A B k S p v ↔ BUCoeff Q e o A B h p v) := by
  obtain ⟨x,hx,nx,old,R,b,l,G,cr,lr,bl,pow,path,left⟩ :=
    (bic_corners w hA hB mask nh ht nt gap two).mp first
  obtain ⟨y,hy,ny,_,S,c,k,H,cs,ls,ck,next,more,right⟩ :=
    (bic_corners w hA hB mask nh ht nt gap two).mp second
  obtain ⟨r,hr,nr,both⟩ := bv_join w (bv_keep hx nx) (bv_keep hy ny)
  refine ⟨r,R,S,l,k,G,H,hr,nr,fun p hp pr => old p hp (both p hp pr).1,
    ⟨R,b,l,G,cr,lr,bl,pow,path,fun p hp pr => left p hp (both p hp pr).1⟩,
    ⟨S,c,k,H,cs,ls,ck,next,more,fun p hp pr => right p hp (both p hp pr).2⟩,
    cr,cs,pow,next,path,more,fun _ ha => bic_supply w hr nr ha,?_⟩
  intro a u p prod hp pu
  obtain ⟨px,py⟩ := both p hp (bic_avoids w prod p hp pu)
  obtain ⟨run,grid,_⟩ := left p hp px
  obtain ⟨step,count,_⟩ := right p hp py
  exact ⟨run,step,bic_balance w hA hB ((bu_mask w hA hB).2 h mask).1 two ij pow next hp grid count⟩

#print axioms bic_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
