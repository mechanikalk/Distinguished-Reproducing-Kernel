import BVPick
import BVFit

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- Can the prime readings be obtained by removing actual independent
    points? The number of points is left unspecified. -/
def BVRealize (Q : X → X → Prop) (e o A B : X) (G : X → X → Prop) : Prop :=
  ∃ s C F, BVPick Q e o A B s C F ∧ BVFit Q e o A B F G

theorem bv_realize (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) j G) :
    BUIndependent Q e o A B j ↔ BVRealize Q e o A B G := by
  constructor
  · rintro ⟨C,chain⟩
    obtain ⟨F,pick⟩ := bv_pick chain
    exact ⟨j,C,F,pick,(bv_fit w hA hB mask nh (bv_forget w pick).2.1 path).mpr am_refl⟩
  rintro ⟨s,C,F,pick,fit⟩
  obtain ⟨chain,marks,_⟩ := bv_forget w pick
  exact ⟨C,bu_index w chain ((bv_fit w hA hB mask nh marks path).mp fit)⟩

/-- Test a single reading in two ways. Only the original curve is used. -/
def BVClaim (Q : X → X → Prop) (e o A B h : X) : Prop :=
  ∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G →
    (BVRealize Q e o A B G ↔ BOThin Q e o G)

theorem bv_claim (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) :
    BUClaim Q e o A B h ↔ BVClaim Q e o A B h := by
  have src := bu_reading w hA hB mask
  have data := src.1
  have same : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun x _ _ hx nx => data.2.2 x x _ _ hx nx am_refl
  constructor
  · intro eq j G path
    exact (bv_realize w hA hB mask nh path).symm.trans
      ((eq j (bo_layer w data path).1).trans (bo_replace w data data same path am_refl))
  intro eq j hj
  obtain ⟨G,path⟩ := src.2.2.1 j hj
  exact (bv_realize w hA hB mask nh path).trans
    ((eq j G path).trans (bo_replace w data data same path am_refl).symm)

#print axioms BVRealize
#print axioms bv_realize
#print axioms BVClaim
#print axioms bv_claim
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
