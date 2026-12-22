import ParticleFactorVariable
import ParticleFactorCritical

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

/-- There is a unique product table, whether or not the two inputs
    are jointly complete. Its displacement test recovers exactly
    the earlier diagonal and full comparison tests. -/
theorem particle_factor_cases (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (left : ∃ A', PairResolution Q e o F' A')
    (right : ∃ B', PairResolution Q e o G' B') :
    ∃ H', PowerSpace Q e o K r H' ∧ SectionProduct Q e o F' G' H' ∧
      (∀ T', SectionSpan Q e o (fun _ => True) K T' → SectionProduct Q e o F' G' T' → Equivalent H' T') ∧
      ((∃ R', SplitMotion Q K H' R') ↔ PairResolution Q e o F' G') ∧
      ((∃ R', SplitMotion Q K H' R') ↔ DiagonalPair Q e o F' G') ∧
      ∀ A' B', (∃ C', PairResolution Q e o A' C') → (∃ D', PairResolution Q e o B' D') →
        (SectionProduct Q e o A' B' H' ↔
          (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
            SectionRatio Q e o F' A' a ∧ SectionRatio Q e o G' B' b) ∨
          (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
            SectionRatio Q e o F' B' a ∧ SectionRatio Q e o G' A' b)) := by
  have linear : ∀ F', (∃ A', PairResolution Q e o F' A') → PowerSpace Q e o K e F' := by
    rintro U' ⟨_,pair⟩
    obtain ⟨u,_,_,label,_⟩ := (particle_resolution_labels w kc lp).mp pair
    exact (particle_primitive_label w kc two three).mpr ⟨u,label⟩
  have pf := linear F' left
  have pg := linear G' right
  obtain ⟨H',ph,prod,uniq⟩ := particle_product_unique w kc two three pf pg
  have hit := particle_factor_iff w kc lp two three left right ph.1 prod
  have eq := particle_diagonal_exact w kc lp two three (F':=F') (G':=G')
  refine ⟨H',ph,prod,uniq,hit,hit.trans ⟨fun pair => (eq.mp pair).2.2,
    fun diag => eq.mpr ⟨pf.1,pg.1,diag⟩⟩,?_⟩
  intro A' B' ca cb
  exact particle_factor_class w kc lp left right (fun x => (particle_span w kc two three ph.1 x).1)
    prod ca cb

#print axioms particle_factor_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
