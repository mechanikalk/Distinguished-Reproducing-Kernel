import BVSight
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

/-- For two fitted lists, even agreement at every positive index
    recovers exactly the number of marks. The same holds after summing
    twice. Equality at that depth also gives the same size test. -/
theorem bv_totals (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (left : BVList Q e o A B s F) (right : BVList Q e o A B r H)
    (first : BORepeat Q e o (BUCoeff Q e o A B h) j G) (fit : BVFit Q e o A B F G)
    (second : BORepeat Q e o (BUCoeff Q e o A B h) k I) (also : BVFit Q e o A B H I) :
    (BOAgree Q e o G I ↔ SameRow Q s r) ∧
    (BOAgree Q e o (BOTotal Q e o G) (BOTotal Q e o I) ↔ SameRow Q s r) ∧
    (SameRow Q s r → (BOThin Q e o G ↔ BOThin Q e o I)) := by
  have sj := (bv_fit w hA hB mask nh left first).mp fit
  have rk := (bv_fit w hA hB mask nh right second).mp also
  have read := (bu_reading w hA hB mask).2.2.2
  have agree := (read j G first).2.2.2 k I second
  have totals : BOAgree Q e o (BOTotal Q e o G) (BOTotal Q e o I) ↔ SameRow Q s r :=
    ⟨fun eq => am_trans sj (am_trans (agree.mp eq) (am_rev rk)),
     fun sr => agree.mpr (am_trans (am_rev sj) (am_trans sr rk))⟩
  have src := (read j G first).1
  have out := (read k I second).1
  refine ⟨(bo_total_iff w src out).symm.trans totals,totals,?_⟩
  intro sr
  have eq := totals.mpr sr
  exact ⟨bo_thin w src eq,bo_thin w out (fun x u v hx nx l r => am_rev (eq x v u hx nx r l))⟩

/-- Each list has a fit. Compare the two observations of the same lists
    without assuming that either list was selected independently. -/
def BVCompare (Q : X → X → Prop) (e o A B : X) : Prop :=
  ∀ s F, BVList Q e o A B s F →
    (∀ r H, BVList Q e o A B r H → (BVSight Q e o F H ↔ ∀ x y, F x y ↔ H x y)) ∧
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
      (∃ G, BORepeat Q e o (BUCoeff Q e o A B h) s G ∧ BVFit Q e o A B F G) ∧
      ∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G → BVFit Q e o A B F G →
        ∀ r H, BVList Q e o A B r H →
          ∀ k I, BORepeat Q e o (BUCoeff Q e o A B h) k I → BVFit Q e o A B H I →
            (BOAgree Q e o G I ↔ SameRow Q s r) ∧
            (BOAgree Q e o (BOTotal Q e o G) (BOTotal Q e o I) ↔ SameRow Q s r) ∧
            (SameRow Q s r → (BOThin Q e o G ↔ BOThin Q e o I))

theorem bv_compare (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) : BVCompare Q e o A B := by
  intro s F left
  refine ⟨fun _ _ => bv_sight w hA hB left,?_⟩
  intro h mask nh
  have hs := left (fun a _ => rc_count Q e o a) (fun _ => rc_null)
    (fun _ _ _ _ _ old step _ _ => rc_succ old step)
  obtain ⟨G,path⟩ := (bu_reading w hA hB mask).2.2.1 s hs
  refine ⟨⟨G,path,(bv_fit w hA hB mask nh left path).mpr am_refl⟩,?_⟩
  exact fun _ _ first fit _ _ right _ _ => bv_totals w hA hB mask nh left right first fit

#print axioms bv_totals
#print axioms BVCompare
#print axioms bv_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
