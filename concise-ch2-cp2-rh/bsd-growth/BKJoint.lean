import BKGrowth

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

/-- Compare necessary consequences at the same depth. Nothing here
    assumes that the two decisions agree. -/
def BKJoint (Q : X → X → Prop) (e o A B h : X) : Prop :=
  (BUClaim Q e o A B h ↔ BKQuestion Q e o A B h) ∧
  ∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G →
    BKGrowth Q e o G ∧
    ∀ t, IntrinsicSum Q j e t →
      (BUIndependent Q e o A B t ↔ BKMore Q e o A B j) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) t ↔ BKBalance Q e o G) ∧
      (BUIndependent Q e o A B t → BKMarks Q e o A B j ∧
        ∀ k, rc_count Q e o k → BVOutside Q e o (fun p =>
          ∀ v r, G p v → IntrinsicSum Q v k r → Within Q e o r p)) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) t →
        BKCancel Q e o G ∧ ∃ n, BKDown Q e o G n ∧ BKDown Q e o (BUCoeff Q e o A B h) n)

theorem bk_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) : BKJoint Q e o A B h := by
  have data := (bu_reading w hA hB mask).1
  have same : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun x _ _ hx nx => data.2.2 x x _ _ hx nx am_refl
  refine ⟨bk_question w hA hB mask,?_⟩
  intro j G path
  have unit := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨hj,src⟩ := bo_layer w data path
  have growth := bk_growth w src unit
  refine ⟨growth,?_⟩
  intro t jt
  have arith := bu_advance (A:=A) (B:=B) w hj jt
  have series := bo_replace w data data same (bo_more path jt) am_refl
  refine ⟨arith.trans (bk_more w),series.trans growth.2.1,?_,?_⟩
  · intro indep
    have marks := bk_marks w (arith.mp indep)
    exact ⟨marks,fun _ hk => bk_margin w hA hB mask nh marks hk path⟩
  intro small
  have forced := growth.2.2.1 (series.mp small)
  obtain ⟨n,neg⟩ := growth.2.2.2.1 forced
  exact ⟨forced,n,neg,bk_earlier w data path neg⟩

theorem bk_universal (w : rw_marked Q e o f M D P) :
    BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BKQuestion Q e o A B h := by
  constructor
  · exact fun eq A B hA hB h mask nh =>
      (bk_question w hA hB mask).mp (eq A B hA hB h mask nh)
  exact fun eq A B hA hB h mask nh =>
    (bk_question w hA hB mask).mpr (eq A B hA hB h mask nh)

#print axioms BKJoint
#print axioms bk_joint
#print axioms bk_universal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
