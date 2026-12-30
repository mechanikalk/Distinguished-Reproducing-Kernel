import BZfMute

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- At a nonfading depth the unique multiplicity that persists is
    the sum of lengths less the length of the actual intersection. -/
theorem bzf_classify (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (first : BCuList Q e o A B j F) (second : BCuList Q e o A B l R)
    (sum : IntrinsicSum Q j l i) :
    ∃ s q J, IntrinsicSum Q s q i ∧ BCuList Q e o A B q J ∧
      (∀ x y, J x y ↔ F x y ∧ R x y) ∧
      (SameRow Q q o ↔ ∀ x y, F x y → ¬ R x y) ∧
      ∀ a, BZfMute Q e o A B i r (fun x y => F x y ∨ R x y) G a ↔
        BOFades Q e o (BUCoeff Q e o A B h) i ∨ ¬ SameRow Q a s := by
  obtain ⟨s,q,J,sq,both,meet,apart,out⟩ := bzf_union w hA hB first second sum
  exact ⟨s,q,J,sq,both,meet,apart,bzf_mute w hA hB mask nh path hr nr out⟩

theorem bzf_full (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (first : BCuList Q e o A B j F) (second : BCuList Q e o A B l R)
    (sum : IntrinsicSum Q j l i) :
    ¬ BZfMute Q e o A B i r (fun x y => F x y ∨ R x y) G i ↔
      (∀ x y, F x y → ¬ R x y) ∧ ¬ BOFades Q e o (BUCoeff Q e o A B h) i := by
  obtain ⟨s,q,_,sq,_,_,apart,all⟩ := bzf_classify w hA hB mask nh path hr nr first second sum
  constructor
  · intro persists
    have eq := (hs_row_cases w i s).resolve_right (fun ne => persists ((all i).mpr (.inr ne)))
    have qo := (an_group w).cancel sq
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) s).2 eq
    exact ⟨apart.mp qo,fun fade => persists ((all i).mpr (.inl fade))⟩
  rintro ⟨disjoint,bad⟩ mute
  have eq := am_rev ((rc_add_zero w (apart.mpr disjoint)).mp sq)
  exact ((all i).mp mute).elim bad (fun ne => ne eq)

#print axioms bzf_classify
#print axioms bzf_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
