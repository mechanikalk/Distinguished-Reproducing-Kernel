import BYxSignal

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Fix the common point reading before taking the prime and its
    cutoff. At every eligible prime the same cutoff excludes either
    a common signal or an individual hit on the empty list. -/
theorem byx_tail (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (common : ∃ z, BZkRead Q e o r C (BUPoint Q e o A B) z ∧
      BZkRead Q e o r H' (BUPoint Q e o A B) z) :
    BOFades Q e o (BUCoeff Q e o A B h) i ↔
      BVOutside Q e o (fun p => ∃ b, rc_count Q e o b ∧ BYxClear Q e o A B i G C H' r p b) := by
  have empty : BVPick Q e o A B o (fun _ => False) (fun _ _ => False) :=
    fun _ start _ => start o am_refl
  have signal := byx_signal w hA hB mask path hr ar br
  refine (byp_fades w hA hB mask nh empty path).trans ?_
  constructor
  · intro quiet
    refine bv_map (bv_join w signal quiet) ?_
    rintro p _ ⟨test,b,hb,none⟩
    refine ⟨b,hb,?_⟩
    intro a N v k ha na ba read meet
    obtain ⟨x,y,hit⟩ := ((test a N v k ha na read C H').mp meet).1
    exact none a N v k ha na ba read x y hit
  intro clear
  refine bv_map (bv_join w signal clear) ?_
  rintro p _ ⟨test,b,hb,none⟩
  refine ⟨b,hb,?_⟩
  intro a N v k ha na ba read x y hit
  exact none a N v k ha na ba read
    ((test a N v k ha na read C H').mpr ⟨⟨x,y,hit⟩,common⟩)

#print axioms byx_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
