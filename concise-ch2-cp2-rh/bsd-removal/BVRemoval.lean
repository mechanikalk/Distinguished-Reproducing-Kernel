import BVOrigin
import BVCompare
import BVPower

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

/-- Reading the next layer at a prime power requires just the old
    reading there and the shorter power on the new layer. -/
def BVUpdate (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ p k d b u v t, CountPrime Q e o p → rpow_at Q e o p k d →
    am_mul Q e o p d b → BODiv Q e o G d u → G b v → BODiv Q e o G b t →
    IntrinsicSum Q u v t

/-- All points and all coefficient readings here use the same A and B.
    Every choice of signs on an independent path is covered. -/
def BVRemoval (Q : X → X → Prop) (e o A B : X) : Prop :=
  BVCompare Q e o A B ∧
  (∀ s F, BVList Q e o A B s F → BVLoss Q e o A B s F) ∧
  (∀ s C, BUChain Q e o A B s C → ∃ F, BVPick Q e o A B s C F) ∧
  (∀ s C F, BVPick Q e o A B s C F →
    BUChain Q e o A B s C ∧ BVList Q e o A B s F ∧ ∀ x y, F x y → C x) ∧
  ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    (BUClaim Q e o A B h ↔ BVClaim Q e o A B h) ∧
    ∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G →
      BOData Q e o G ∧ BVUpdate Q e o G ∧
      (∀ s F, BVList Q e o A B s F → (BVFit Q e o A B F G ↔ SameRow Q s j)) ∧
      (BUIndependent Q e o A B j ↔ BVRealize Q e o A B G)

theorem bv_removal (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) : BVRemoval Q e o A B := by
  refine ⟨bv_compare w hA hB,fun _ _ => bv_loss w hA hB,fun _ _ => bv_pick,
    fun _ _ _ => bv_forget w,?_⟩
  intro h mask nh
  refine ⟨bv_claim w hA hB mask nh,?_⟩
  intro j G path
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  exact ⟨data,fun _ _ _ _ _ _ _ => bv_power w data,
    fun _ _ marks => bv_fit w hA hB mask nh marks path,bv_realize w hA hB mask nh path⟩

theorem bv_universal (w : rw_marked Q e o f M D P) :
    BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BVClaim Q e o A B h := by
  constructor
  · exact fun eq A B hA hB h mask nh =>
      (bv_claim w hA hB mask nh).mp (eq A B hA hB h mask nh)
  exact fun eq A B hA hB h mask nh =>
    (bv_claim w hA hB mask nh).mpr (eq A B hA hB h mask nh)

#print axioms BVUpdate
#print axioms BVRemoval
#print axioms bv_removal
#print axioms bv_universal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
