import ParticleDiagonalExact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The square test, a shared reversal, and two distinct perpendicular
    labels all follow from the one diagonal identity in the compact span. -/
theorem particle_diagonal_closure (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G') (test : DiagonalPair Q e o F' G') :
    (F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ∧
      (G' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o G' G' H') ∧
      (¬ ∃ a, SectionRatio Q e o F' G' a) ∧
      (∃ R', ReverseReading K L R' ∧ (∀ x y, R' x y → K x y e ∧ L x y e) ∧ PartnerRead Q e o R' F' G') ∧
      ∃ u v, PlaneFrame Q e o e u v ∧ (∀ x a, F' x a ↔ ap_value Q e o x u a) ∧
        (∀ x a, G' x a ↔ ap_value Q e o x v a) ∧ F' u e ∧ F' v o ∧ G' u o ∧ G' v e := by
  have pair := (particle_diagonal_exact w kc lp two three).mpr ⟨sf,sg,test⟩
  obtain ⟨u,v,frame,lf,lg⟩ := (particle_resolution_labels w kc lp).mp pair
  obtain ⟨fu,fv,gu,gv,_,_,diff,_⟩ := particle_primitive_swap w kc lp frame lf lg
  have rev := ((particle_partner_resolution w kc lp).mp pair).2.2
  exact ⟨(particle_square_exact w kc two three sf).mpr
      ((particle_primitive_label w kc two three).mpr ⟨u,lf⟩),
    (particle_square_exact w kc two three sg).mpr
      ((particle_primitive_label w kc two three).mpr ⟨v,lg⟩),
    diff,rev,u,v,frame,lf,lg,fu,fv,gu,gv⟩

#print axioms particle_diagonal_closure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
