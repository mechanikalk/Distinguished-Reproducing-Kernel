import BYiLayer
import BYcJoint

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

/-- All prime divisors of every eligible spacing meet the tests
    on the same prescribed chain, before taking any large sum.
    The filters are on the spacing, never on the coefficient. -/
theorem byi_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (chain : BUChain Q e o A B i C) :
    ∃ F G, BVPick Q e o A B i C F ∧ BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
    ∀ r d, rc_count Q e o r → ¬ SameRow Q r o → rc_count Q e o d →
      ∃ l, rc_count Q e o l ∧ Within Q e o d l ∧ BYiFinite Q e o G r l ∧
        (∀ t s p, BACovers Q e o l t → BSpAvoid Q e o t s → CountPrime Q e o p → CountDvd Q e o p s →
          ¬ CountDvd Q e o p h ∧ BPySteps Q e o A B h p i C F G ∧
          BXqGrid Q e o A B h p ∧ BXqLink Q e o (BUCoeff Q e o A B h) i p) ∧
        ∀ j, IntrinsicSum Q i e j → BOFades Q e o (BUCoeff Q e o A B h) j →
          BYiLate Q e o G r l ∧
            ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BACovers Q e o l t ∧ BYiFixed Q e o G r t := by
  obtain ⟨F,pick⟩ := bv_pick chain
  obtain ⟨G,path,steps⟩ := bpy_steps w hA hB mask nh pick
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨a,ha,na,all⟩ := bv_join w steps (bxq_link w hA hB mask nh hi)
  refine ⟨F,G,pick,path,?_⟩
  intro r d hr nr hd
  obtain ⟨b,ab⟩ := (an_group w).reversible.toProbeSum.total a d
  obtain ⟨l,hl,bl,finite⟩ := byi_core w A B h hA hB mask nh i G path r b hr nr (count_add w ha hd ab)
  refine ⟨l,hl,within_trans w ⟨a,ha,an_swap w ab⟩ bl,finite,?_,
    fun j ij fade => (byi_layer w hA hB mask path ij fade).2 r l hl finite⟩
  intro t s p cover avoid hp ps
  have at' := cover a ha na (within_trans w ⟨d,hd,ab⟩ bl)
  obtain ⟨ins,keep,grid,link⟩ := all p hp (fun pa => avoid p hp ps (cd_trans w pa at'))
  exact ⟨keep,ins,grid,link⟩

#print axioms byi_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
