import BQtFace
import BQtRoom
import BQtAccuracy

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

/-- Any actual last generator works. The two grids are fixed before
    the coefficient representative or the observation interval. -/
def BQtPair (Q : X → X → Prop) (e o A B h q i j : X) (C : X → Prop)
    (F : X → X → Prop) (x y : X) : Prop :=
  ∃ R S l k z, BVPick Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) ∧
    IntrinsicSum Q z y o ∧ BCuDouble Q e o A B x z y R S ∧
    BCuCorners Q e o A B i C F R ∧
    BCuCorners Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) S ∧
    rpow_at Q e o q i l ∧ rpow_at Q e o q j k ∧
    ∀ G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      BORepeat Q e o (BUCoeff Q e o A B h) j (BODiv Q e o G) ∧
      BVOutside Q e o (BQtFace Q e o A B h j l k x C F G R S) ∧
      BQtRoom Q e o A B h C F (BODiv Q e o G) S x y
        (BQtFace Q e o A B h j l k x C F G R S) ∧
      BQtAccuracy Q e o (BODiv Q e o G)

theorem bqt_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e q) (ij : IntrinsicSum Q i e j)
    (first : BVPick Q e o A B i C F) (pt : BUPoint Q e o A B x y)
    (free : BUFree Q e o A B C x) :
    BQtPair Q e o A B h q i j C F x y := by
  obtain ⟨chain,list,sub⟩ := bv_forget w first
  have closed := (bu_closed w chain).2
  have second : BVPick Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) :=
    fun _ start step => step i j C F x y (first _ start step) ij pt free
  obtain ⟨R,b,l,cr,marks,bl,pow⟩ := bcu_count w hA hB mask nh two first
  have grp := an_group w
  obtain ⟨z,yz⟩ := grp.reversible.onto y o
  have zy := an_swap w yz
  obtain ⟨c,lb⟩ := grp.reversible.toProbeSum.total l b
  obtain ⟨k,ll⟩ := grp.reversible.toProbeSum.total l l
  obtain ⟨S,new,rule⟩ := bcu_double w hA hB mask nh closed pt free.1 zy marks
    (bcu_inside w cr).2 bl lb
  have ck := (rc_add_step w bl lb).mp ll
  have pow' := rpow_succ pow ij ((ri_double w two).mpr ll)
  refine ⟨R,S,l,k,z,second,zy,rule,cr,?_,pow,pow',?_⟩
  · exact fun T start more => more i j C F R S x y z (cr T start more) ij pt free zy rule
  intro G path
  have fresh : BVFresh Q F x := fun a b hit xa =>
    free.1 (closed.2.1 a x (sub a b hit) (am_rev xa))
  have face := bqt_face w hA hB mask nh two ij first pt free cr rule marks new bl ck pow pow' path
  have next := bo_more path ij
  exact ⟨next,face,bqt_room w hA hB mask nh next list ij closed pt free fresh new face,
    bqt_accuracy w hA hB mask nh next⟩

#print axioms BQtPair
#print axioms bqt_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
