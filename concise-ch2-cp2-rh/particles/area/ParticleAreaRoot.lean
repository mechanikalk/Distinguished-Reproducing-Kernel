import ParticleTripodReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Both signs are realized by the independent phase construction.
    A matching square forces one of those two rows. -/
theorem particle_area_root (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (neg : IntrinsicSum Q e g o) :
    (∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) ↔
    ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
      ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e := by
  have forward : ∀ c, (∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
      ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) →
      ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g := by
    rintro c ⟨C,star,opp,h,ab,rh⟩
    have ra := am_star_axis w star
    obtain ⟨i,aa,_⟩ := am_total w ra c
    have ih := ag_distrib w opp aa ab (am_zero_right w ra)
    obtain ⟨_,ri,_⟩ := am_total w (ad_axis w rh) i
    have back := ag_distrib w (an_swap w ih) rh ri (am_zero_right w (ad_axis w rh))
    exact ⟨i,aa,am_move w ri am_refl am_refl (an_unique w back neg)⟩
  refine ⟨?_,forward c⟩
  rintro ⟨i,cc,ri⟩
  obtain ⟨a,b,_,ab,_,_,_,roots⟩ := particle_tripod_phase w two neg
  obtain ⟨_,aa,ra⟩ := forward a ((roots a).mpr (.inl am_refl))
  have ai := (am_cancel w (ri_two_live w two) ra ri).mpr am_refl
  apply (roots c).mpr
  rcases rr_square_split w (am_move w aa am_refl am_refl ai) cc with eq|ac
  · exact .inl (am_rev eq)
  exact .inr (an_unique w ac ab)

#print axioms particle_area_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
