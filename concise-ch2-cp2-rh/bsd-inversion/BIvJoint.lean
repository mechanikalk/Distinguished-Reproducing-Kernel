import BIvEarlier
import BIvMatch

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

/-- Compare every permitted presentation to the same equation. Its
    normalized prime edges determine the input. Any prime in the
    output then detects the depth. At that depth neither test can
    be changed by switching representatives. -/
def BIvJoint (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h : X) : Prop :=
  BUReading Q e o A B h ∧ BBProjection Q e o f K L A B h ∧ BUCoeff Q e o A B h e e ∧
  ∀ g, BUMask Q e o A B g → ∀ F, BOData Q e o F → F e e →
    BBEdges Q e o g (BBLabel Q e o f K L A B) F →
    BOAgree Q e o (BUCoeff Q e o A B h) F ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∀ j H, BORepeat Q e o F j H →
    (∀ p x y, CountPrime Q e o p → G p x → H p y → (SameRow Q x y ↔ SameRow Q i j)) ∧
    (SameRow Q i j →
      BOAgree Q e o G H ∧
      (∀ n x, BOTotal Q e o G n x ↔ BOTotal Q e o H n x) ∧
      (∀ l n x, BOTotal Q e o (BSpSlice Q e o G l) n x ↔
        BOTotal Q e o (BSpSlice Q e o H l) n x) ∧
      (∀ n t C U, (BSgBuild Q e o A B n t G C U ↔ BSgBuild Q e o A B n t H C U) ∧
        (BSgFit Q e o A B U G ↔ BSgFit Q e o A B U H)) ∧
      (∀ n, IntrinsicSum Q e e n → CountPrime Q e o n →
        ∀ s d t, rpow_at Q e o n s d → am_mul Q e o n d t →
          (BUIndependent Q e o A B i ↔ BSgRealize Q e o A B n t H)) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOThin Q e o H) ∧
      ∀ a b, rc_count Q e o a → ¬ SameRow Q a o → IntrinsicSum Q i a b →
        BOFades Q e o (BUCoeff Q e o A B h) b → BIvAll Q e o H a ∧ BIvRate Q e o H a)

theorem biv_joint (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    BIvJoint Q e o f K L A B h := by
  have law := bu_reading w hA hB mask
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  refine ⟨law,bb_projection w kc lc hA hB ((bu_mask w hA hB).2 h mask).1,one,?_⟩
  intro g other F out unit edges
  have same := biv_project w kc lc hA hB mask other out unit edges
  refine ⟨same,?_⟩
  intro i G left j H right
  refine ⟨fun _ _ _ => biv_prime w law.1 out one unit same left right,?_⟩
  intro ij
  have eq := (bo_layers w law.1 out left right ij).mpr same
  have data := (bo_layer w law.1 left).2
  have dst := (bo_layer w out right).2
  have rev : BOAgree Q e o H G := fun _ _ _ hi ni a b => am_rev (eq _ _ _ hi ni b a)
  obtain ⟨plain,cleared,ordered⟩ := biv_exact (A:=A) (B:=B) w data dst eq
  refine ⟨eq,plain,cleared,ordered,?_,bo_replace w law.1 out same right ij,?_⟩
  · intro n two prime s d t pow nt
    have reach := bmo_reach w two prime hA hB mask nh pow nt
    exact (bsg_rank w hA hB mask nh left reach).trans
      ⟨biv_realize w data dst eq,biv_realize w dst data rev⟩
  intro a b ha na ia fade
  obtain ⟨I,path⟩ := bo_supply (F:=H) ha
  have hit := (bo_replace w law.1 out same (bsp_join w (bsp_index w right (am_rev ij)) path ia)
    am_refl).mp fade
  have all := biv_earlier w dst ha na ⟨I,path,hit⟩
  exact ⟨all,biv_original w dst all⟩

#print axioms BIvJoint
#print axioms biv_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
