import HZCut
import HZDifference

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
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- A difference is blank against any test where the two old
    readings agree. -/
theorem hz_cancel (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (rw : HTValid Q e W) (ru : HTValid Q e U)
    (diff : HYPlus Q e o F W B U) (ry : HTValid Q e Y)
    (eq : HMSame Q e o F W U Y) (by' : HTPair Q e o F B Y x) : SameRow Q x o := by
  obtain ⟨_,wy⟩ := ht_pair_total w idx rw ry
  obtain ⟨_,uy⟩ := ht_pair_total w idx ru ry
  exact (an_group w).cancel (diff Y ry _ _ _ wy by' uy)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) _).2 (am_rev (eq _ _ wy uy))

/-- A difference retains the original reading against every test
    missed by the removed column. -/
theorem hz_retain (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (rw : HTValid Q e W) (diff : HYPlus Q e o F W B U) (ry : HTValid Q e Y)
    (off : ∀ x, HTPair Q e o F W Y x → SameRow Q x o) : HMSame Q e o F B U Y := by
  intro x y by' uy
  obtain ⟨_,wy⟩ := ht_pair_total w idx rw ry
  exact (rc_add_zero w (off _ wy)).mp (an_swap w (diff Y ry _ _ _ wy by' uy))

/-- Correct an arbitrary observer at one new value. The projection
    exists even when its reading is already zero. -/
theorem hz_remove (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (choose : HYChoose I X) (seed : HOSpace Q e o F R N) (ru : HOSpace Q e o F R U)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h Y Z) :
    ∃ B, HOSpace Q e o F R B ∧ (HMCore Q e o F R N U → HMCore Q e o F R N B) ∧
      (∀ V W, HMEigen Q e o F R (HMCore Q e o F R N) h V W →
        ∀ x, HTPair Q e o F B V x → SameRow Q x o) ∧
      ∀ V, HTValid Q e V → (∀ x, HTPair Q e o F Y V x → SameRow Q x o) →
        HMSame Q e o F B U V := by
  have ry := ho_valid ev.1.1.1
  obtain ⟨_,yy,ny⟩ := ev.2.1
  obtain ⟨C,part⟩ := hw_part w idx (ho_valid ru) ry yy ny
  obtain ⟨a,scale⟩ := part.2.1
  have core := hy_keep w idx ev.1.1 part.1 scale
  obtain ⟨B,rb,keep,diff⟩ := hz_difference w idx choose ru core
  refine ⟨B,rb,keep,?_,?_⟩
  · intro V W other _ bv
    have rv := ho_valid other.1.1.1
    obtain ⟨_,_,scaled⟩ := hw_scale w idx seed ev other
    apply hz_cancel w idx part.1 (ho_valid ru) diff rv _ bv
    intro x y cv uv
    obtain ⟨_,vc⟩ := ht_pair_total w idx rv part.1
    obtain ⟨_,vu⟩ := ht_pair_total w idx rv (ho_valid ru)
    exact am_star_congr w (ht_pair_star w idx vc cv) (ht_pair_star w idx vu uv)
      (hw_test w idx (ho_valid ru) ry part scaled vc vu)
  intro V rv off
  refine hz_retain w idx part.1 diff rv ?_
  intro x cv
  obtain ⟨_,yv⟩ := ht_pair_total w idx ry rv
  exact (am_zero w (scale V rv _ _ yv cv)).mpr (.inr (off _ yv))

#print axioms hz_cancel
#print axioms hz_retain
#print axioms hz_remove
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
