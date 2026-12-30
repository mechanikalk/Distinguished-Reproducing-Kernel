import ParticleSquareExact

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

/-- At a live input the partner measurements can replace a check
    at the origin. Neither the order nor a choice of reference
    direction occurs in the test on the right. -/
theorem particle_square_exchange (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) :
    (F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ↔
      ((∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ∧
        TwoPartnerLines Q e o K L F' ∧ ¬ KeepsPartnerLine Q e o K L F') := by
  constructor
  · intro test
    have ph := (particle_square_exact w kc two three sf).mp test
    refine ⟨test.2,particle_pair_cover (particle_pair_global w kc lp two three ph live),?_⟩
    intro keep
    obtain ⟨R',rev,cells⟩ := particle_reverse_exists w kc lp
    obtain ⟨G',a,sg,fg,mul⟩ := keep R' rev cells
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    exact particle_partner_odd w kc lp two three rev cells en
      (rpow_one w (an_axis w en).1) ph sg fg live ⟨a,mul⟩
  rintro ⟨sq,cover,no⟩
  obtain ⟨j,_,ph,_⟩ := particle_pair_order w kc lp two three four sf live cover
  obtain ⟨x,z,hx,nz⟩ := live
  obtain ⟨_,_,pow,act,hit⟩ := ph.2 o x o z am_zero_left hx
  rcases rpow_cases pow with ⟨jo,_⟩|⟨_,_,_,_,mul⟩
  · exact (no (particle_product_suffices w kc lp two three four sf
      ⟨x,z,hx,nz⟩ (.inl ⟨sf,particle_power_rows w ph.2 jo⟩))).elim
  have out := (am_zero w act).mpr (.inl ((am_zero w mul).mpr (.inl am_refl)))
  exact ⟨particle_section_rows w kc sf hit out,sq⟩

#print axioms particle_square_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
