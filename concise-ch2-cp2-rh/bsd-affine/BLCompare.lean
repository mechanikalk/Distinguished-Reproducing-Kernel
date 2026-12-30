import BLMark
import BLClose
import BLPower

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- Two independent tests of one reading. Every count admits such a
    reading, and any two at that depth agree on every positive input. -/
def BLCompare (Q : X → X → Prop) (e o A B h j : X) : Prop :=
  (∃ G, BLLayer Q e o (BUCoeff Q e o A B h) j G) ∧
  ∀ G, BLLayer Q e o (BUCoeff Q e o A B h) j G →
    (BUIndependent Q e o A B j ↔ BLRealize Q e o A B G) ∧
    (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BLClose Q e o G) ∧
    ∀ s H, BVList Q e o A B s H → (BLAffine Q e o A B H G ↔ SameRow Q s j)

theorem bl_compare (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hj : rc_count Q e o j) : BLCompare Q e o A B h j := by
  have law := bu_reading w hA hB mask
  have data := law.1
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  obtain ⟨F,path⟩ := law.2.2.1 j hj
  refine ⟨⟨_,bl_layer w data unit path⟩,?_⟩
  intro G layer
  have src := (bo_layer w data path).2
  have one := bk_unit w unit path
  have ret := bl_layer_return w data unit path layer
  have coeff := layer.1
  have refl : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun x _ _ hx nx => data.2.2 x x _ _ hx nx am_refl
  refine ⟨(bv_realize w hA hB mask nh path).trans (bl_realize w src one coeff ret),
    (bo_replace w data data refl path am_refl).trans (bl_close w src coeff layer.2.1 ret),?_⟩
  intro s H marked
  exact (bl_affine w src one coeff ret).symm.trans (bv_fit w hA hB mask nh marked path)

/-- The unproved equality on the readings which return to the starting
    weights. Neither test is given the number of scans. -/
def BLQuestion (Q : X → X → Prop) (e o A B h : X) : Prop :=
  ∀ G, (∃ j, BLLayer Q e o (BUCoeff Q e o A B h) j G) →
    (BLRealize Q e o A B G ↔ BLClose Q e o G)

theorem bl_question (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) : BUClaim Q e o A B h ↔ BLQuestion Q e o A B h := by
  constructor
  · rintro eq G ⟨j,layer⟩
    obtain ⟨H,path,_⟩ := layer.2.2
    have hj := (bo_layer w layer.1 path).1
    obtain ⟨left,right,_⟩ := (bl_compare w hA hB mask nh hj).2 G layer
    exact left.symm.trans ((eq j hj).trans right)
  intro eq j hj
  obtain ⟨⟨G,layer⟩,all⟩ := bl_compare w hA hB mask nh hj
  obtain ⟨left,right,_⟩ := all G layer
  exact left.trans ((eq G ⟨j,layer⟩).trans right.symm)

theorem bl_universal (w : rw_marked Q e o f M D P) :
    BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BLQuestion Q e o A B h := by
  constructor
  · exact fun eq A B hA hB h mask nh =>
      (bl_question w hA hB mask nh).mp (eq A B hA hB h mask nh)
  exact fun eq A B hA hB h mask nh =>
    (bl_question w hA hB mask nh).mpr (eq A B hA hB h mask nh)

#print axioms BLCompare
#print axioms bl_compare
#print axioms BLQuestion
#print axioms bl_question
#print axioms bl_universal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
