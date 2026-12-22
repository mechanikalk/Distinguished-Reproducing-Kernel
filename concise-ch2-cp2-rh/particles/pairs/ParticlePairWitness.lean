import ParticlePairKeep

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

/-- The oblique witness admits a unique partner line, and it is
    distinct from the original. It has no scalar reference direction. -/
theorem particle_pair_oblique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∃ H', PowerSpace Q e o K r H' ∧ (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
      OnePartnerLine Q e o K L H' ∧ ¬ KeepsPartnerLine Q e o K L H' ∧ ¬ ResolvedLine Q e o K L H' := by
  obtain ⟨F',G',U',_,_,H',fg,_,unit,_,_,ph,_,_,prod,_,_,_,_,live,_,no,unresolved⟩ :=
    particle_product_witness w kc lp two three four
  obtain ⟨_,_,_,_,_,_,_,all⟩ := particle_product_line w kc lp two three four ⟨G',fg⟩ unit ph prod
  refine ⟨H',ph,live,particle_pair_global w kc lp two three ph live,?_,unresolved⟩
  intro keep
  obtain ⟨R',rev,cells⟩ := particle_reverse_exists w kc lp
  obtain ⟨S',a,ss,partner,ratio⟩ := keep R' rev cells
  exact no ((all R' rev cells S' ss partner).mpr ⟨a,ratio⟩)

/-- A distinct partner exists in every attained nonzero order. The
    square order uses the oblique example, while odd orders exclude
    coincidence for every live section. -/
theorem particle_pair_witness (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) :
    (¬ SameRow Q j o) ↔ ∃ H', PowerSpace Q e o K j H' ∧ (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
        OnePartnerLine Q e o K L H' ∧ ¬ KeepsPartnerLine Q e o K L H' := by
  constructor
  · intro nj
    obtain ⟨g,neg,_⟩ := (an_group w).inverse e
    rcases particle_partner_alternative w kc two three neg order with even|odd
    · have jr := ((particle_partner_sign w kc two three neg order).1.mp even).resolve_left nj
      obtain ⟨H',ph,live,one,no,_⟩ := particle_pair_oblique w kc lp two three four
      exact ⟨H',⟨ph.1,particle_power_rows w ph.2 (am_rev jr)⟩,live,one,no⟩
    obtain ⟨H',sh,live,pow⟩ := order
    have ph : PowerSpace Q e o K j H' := ⟨sh,pow⟩
    refine ⟨H',ph,live,particle_pair_global w kc lp two three ph live,?_⟩
    intro keep
    obtain ⟨R',rev,cells⟩ := particle_reverse_exists w kc lp
    obtain ⟨S',a,ss,hs,ratio⟩ := keep R' rev cells
    exact particle_partner_odd w kc lp two three rev cells neg odd ph ss hs live ⟨a,ratio⟩
  rintro ⟨H',ph,live,_,no⟩ jo
  exact no (particle_product_suffices w kc lp two three four ph.1 live
    (.inl ⟨ph.1,particle_power_rows w ph.2 jo⟩))

#print axioms particle_pair_oblique
#print axioms particle_pair_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
