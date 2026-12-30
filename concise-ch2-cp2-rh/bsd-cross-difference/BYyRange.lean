import BYyPeak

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

/-- The exceptional primes here are fixed before any scan is chosen. -/
theorem byy_range (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G) :
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
      ∀ F c r, BARead Q e o A B p F c r →
        (BYySmall Q e o (BMvRead Q e o A B p k F G) ↔ BOFades Q e o (BUCoeff Q e o A B h) k)) := by
  obtain ⟨s,hs,ns,_,all⟩ := byd_both w hA hB mask nh path ((bu_mask w hA hB).2 h mask).1 nh
  refine ⟨s,hs,ns,?_⟩
  intro p hp ps
  obtain ⟨_,keep,law⟩ := all p hp ps
  refine ⟨keep,?_⟩
  intro F c r read
  refine Iff.trans ?_ (law F c r read).symm
  constructor
  · intro thin m hm nm
    obtain ⟨b,hb,late⟩ := thin m hm nm
    refine ⟨b,hb,?_⟩
    intro n u hn nn bn obs
    obtain ⟨x,mu,_⟩ := am_total w (cd_axis w hm) u
    obtain ⟨d,_,sq⟩ := cd_mul w hn hn
    exact ⟨x,d,d,mu,sq,am_one_left,late n u x d hn nn bn obs mu sq⟩
  intro small m hm nm
  obtain ⟨b,hb,late⟩ := small m hm nm
  exact ⟨b,hb,fun n u _ _ hn nn bn obs mu sq =>
    be_read w (late n u hn nn bn obs) mu sq am_one_left⟩

#print axioms byy_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
