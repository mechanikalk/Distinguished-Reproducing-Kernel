import BLjPrime
import BLoChain
import BMdNegative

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Fading anywhere supplies this prime test at every prescribed
    finite depth, including later depths. Keep all cofinite restrictions. -/
theorem blj_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hE : rc_count Q e o E)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) s)
    (outside : BVOutside Q e o E₀) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
      E₀ p ∧ BLjPair Q e o (BUCoeff Q e o A B h) E p := by
  obtain ⟨H,path,thin⟩ := fade
  obtain ⟨p,k,d,y,hp,pt,ph,pd,nk,dy,neg,ok,_,_,up,_⟩ :=
    bmd_negative w hA hB mask nh path thin
      (bv_join w outside (blj_prime w hA hB mask nh hE)) ht nt
  exact ⟨p,hp,pt,ph,ok,up s H path ⟨k,d,y,pd,nk,dy,neg⟩⟩

/-- The extra signs on the common prime do not impose any additional
    depth test on the chain once one fading reading is known. -/
theorem blj_chain (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hE : rc_count Q e o E)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) s) :
    BUIndependent Q e o A B k ↔ ∃ C, ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
        BLoChain Q e o A B h p k C ∧ BLjPair Q e o (BUCoeff Q e o A B h) E p := by
  constructor
  · rintro ⟨C,chain⟩
    have ok := bv_map (blo_common w hA hB mask nh chain)
      (V' := fun p => BLoChain Q e o A B h p k C) (fun _ _ step => step.2)
    exact ⟨C,fun _ ht nt => blj_joint w hA hB mask nh hE fade ok ht nt⟩
  rintro ⟨C,all⟩
  obtain ⟨_,_,_,_,chain,_⟩ := all e (count_one w) (am_one_live w)
  exact ⟨C,fun R start step =>
    chain R start (fun i j T x prev ij pt free _ => step i j T x prev ij pt free)⟩

#print axioms blj_joint
#print axioms blj_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
