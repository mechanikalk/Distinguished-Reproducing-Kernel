import ParticleAlternatingReturn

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

/-- A shared scalar quarter-turn negates every quadratic section.
    For a single-valued assignment invariant under shared motions,
    compatibility with scaling forces each assigned value to vanish.
    Neither additivity nor existence of a value is needed. -/
theorem particle_cyclic_scalar (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) :
    ∀ F : (X → X → Prop) → X → Prop,
      (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
      (∀ H' s a b, PowerSpace Q e o K r H' → am_mul Q e o s a b → F H' a →
        F (SectionScale Q e o s H') b) →
      (∀ T' H' J' a, TableAction K T' → TableAction L T' →
        PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
        SectionMove T' H' J' → F H' a → F J' a) →
      ∀ H' a, PowerSpace Q e o K r H' → F H' a → SameRow Q a o := by
  intro F single scale keep H' a ph hit
  obtain ⟨t,three⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨i,turn⟩ := turn_exists w
  have ri := turn_axis w turn
  obtain ⟨j,_,star,_⟩ := am_star_total w ri
  have self : Equivalent (am_mul Q e o i) (am_mul Q e o i) := fun _ _ => Iff.rfl
  have ck := (hs_phase_central w kc lp star (turn_star w turn star).2 self).1
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have cl := (hs_same_group sol _).2.mp ck
  obtain ⟨g,neg,ii⟩ := turn
  have gain := particle_joint_scalar_gain w kc two three self ph (rpow_succ (rpow_one w ri) two ii)
  have move : SectionMove (am_mul Q e o i) (SectionScale Q e o g H') H' := by
    intro x y xy c
    constructor
    · rintro ⟨d,hd,dc⟩
      obtain ⟨v,hv⟩ := (particle_span w kc two three ph.1 y).1
      exact particle_section_rows w kc ph.1 hv
        (am_congr w (gain x y d v xy hd hv) dc am_refl am_refl)
    intro hc
    obtain ⟨d,hd⟩ := (particle_span w kc two three ph.1 x).1
    exact ⟨d,hd,gain x y d c xy hd hc⟩
  have rg := ad_axis w (sign_unit w neg)
  have scaled := (particle_power_space w kc lp r).2.1.1 g H' rg ph
  obtain ⟨b,ga,_⟩ := am_total w rg a
  have other := keep _ _ _ b ck cl scaled ph move (scale H' g a b ph ga hit)
  exact (an_fixed w ((an_left w neg).mp ga)).mp (single H' a b ph hit other)

#print axioms particle_cyclic_scalar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
