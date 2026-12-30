import BVuSingle
import BCuJoint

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

/-- Choose the two rows from the equation and depth before any
    independent directions. Every chain then gives its own corners,
    with one set of good primes for every subsequent full pass. -/
def BVuJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∃ q, IntrinsicSum Q e e q ∧ CountPrime Q e o q ∧
    ∀ i, rc_count Q e o i → ∃ G W,
      BInStack Q e o (BUCoeff Q e o A B h) i G ∧
      BVuRows Q e o q i (BUCoeff Q e o A B h) G W ∧
      (∀ a H, rc_count Q e o a → IntrinsicSum Q a e i →
        BORepeat Q e o (BUCoeff Q e o A B h) i H →
        (BUIndependent Q e o A B e ↔ BVuTest Q e o A B h q a i H G W)) ∧
      ∀ C, BUChain Q e o A B i C →
        ∃ S V d r, BVPick Q e o A B i C S ∧ BCuCorners Q e o A B i C S V ∧
          BCuList Q e o A B d V ∧ IntrinsicSum Q d e r ∧ rpow_at Q e o q i r ∧
          BVOutside Q e o (fun p => BSzGrid Q e o A B h i r V W G p ∧
            ∀ j H, BORepeat Q e o G j H → BVuJump Q e o i j r (BUCoeff Q e o A B h) H p)

theorem bvu_joint (w : rw_marked Q e o f M D P) (core : BVuCore Q e o) :
    BVuJoint Q e o := by
  intro A B h hA hB mask nh
  obtain ⟨_,⟨q,two,prime,_⟩,_⟩ := (bu_mask w hA hB).2 h mask
  refine ⟨q,two,prime,?_⟩
  intro i hi
  obtain ⟨G,path⟩ := bin_supply (F:=BUCoeff Q e o A B h) hi
  obtain ⟨W,rows⟩ := core q two prime A B h hA hB mask nh i G path
  refine ⟨G,W,path,rows,?_,?_⟩
  · exact fun _ _ ha ai walk => bvu_single w two prime hA hB mask nh path rows walk ha ai
  intro C chain
  obtain ⟨S,pick⟩ := bv_pick chain
  obtain ⟨V,d,r,corners,list,dr,pow⟩ := bcu_count w hA hB mask nh two pick
  exact ⟨S,V,d,r,pick,corners,list,dr,pow,bvu_list w two prime hA hB mask nh path rows list dr pow⟩

#print axioms BVuJoint
#print axioms bvu_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
