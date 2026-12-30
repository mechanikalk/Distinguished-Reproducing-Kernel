import BYcMeet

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Start with each prescribed family. One exclusion puts every
    surviving column under the insertion and coefficient tests.
    That same exclusion is used at every requested weight level. -/
def BYcJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i C, BUChain Q e o A B i C →
      ∃ F G, BVPick Q e o A B i C F ∧ BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
        ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
            (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p s →
              ¬ CountDvd Q e o p t ∧ BPySteps Q e o A B h p i C F G ∧
              ¬ CountDvd Q e o p h ∧ BXqGrid Q e o A B h p ∧
              BXqLink Q e o (BUCoeff Q e o A B h) i p) ∧
            ∀ m k b l N, rc_count Q e o m → rc_count Q e o k →
              rc_count Q e o b → rc_count Q e o l → rc_count Q e o N →
              BYbMeet Q e o G G s m k b l ∨ BXqSpike Q e o (BUCoeff Q e o A B h) N b

theorem byc_joint (w : rw_marked Q e o f M D P) : BYcJoint Q e o := by
  intro A B h hA hB mask nh i C chain
  obtain ⟨F,pick⟩ := bv_pick chain
  obtain ⟨G,path,steps⟩ := bpy_steps w hA hB mask nh pick
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  have link := bxq_link w hA hB mask nh hi
  refine ⟨F,G,pick,path,?_⟩
  intro t ht nt
  obtain ⟨s,hs,ns,good⟩ := bv_join w (bv_keep ht nt) (bv_join w steps link)
  exact ⟨s,hs,ns,good,fun _ _ _ _ _ => byc_meet w hA hB mask nh path hs ns⟩

#print axioms BYcJoint
#print axioms byc_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
