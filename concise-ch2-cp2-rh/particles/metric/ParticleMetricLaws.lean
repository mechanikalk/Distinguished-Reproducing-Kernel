import ParticleMetricMotion
import ParticleMetricSeparation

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

/-- For every second section, the column readings have a unique
    single-valued linear extension to the quadratic space. -/
theorem particle_metric_laws (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a) :
    (∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a) ∧
    (∀ H' I' a b, PowerSpace Q e o K r I' →
      ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r H' I' b → SameRow Q a b) ∧
    (∀ y, ∃ C', QuadraticColumn Q e o K r y C' ∧
      (∀ J', QuadraticColumn Q e o K r y J' → Equivalent C' J') ∧
      ∀ H' a, PowerSpace Q e o K r H' → (ColumnPair Q e o K r H' C' a ↔ H' y a)) ∧
    (∀ H' I' a b, ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r I' H' b →
      am_star Q e o a b) ∧
    (∀ T' H' I' F' G' a, TableAction K T' → SectionMove T' H' F' → SectionMove T' I' G' →
      ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r F' G' a) ∧
    (∀ H', PowerSpace Q e o K r H' →
      ((∀ I', PowerSpace Q e o K r I' → ColumnPair Q e o K r H' I' o) ↔ ∀ x, H' x o)) ∧
    (∀ I' (F : (X → X → Prop) → X → Prop), PowerSpace Q e o K r I' →
      (∀ y C' b c, QuadraticColumn Q e o K r y C' → I' y b → am_star Q e o b c → F C' c) →
      (∀ H' s a b, PowerSpace Q e o K r H' → F H' a → am_mul Q e o s a b →
        F (SectionScale Q e o s H') b) →
      (∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
        F H' a → F J' b → IntrinsicSum Q a b c → F (SectionAdd Q H' J') c) →
      (∀ H' J' a b, PowerSpace Q e o K r H' → F H' a → Equivalent H' J' → SameRow Q a b →
        F J' b) →
      (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
      ∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ ColumnPair Q e o K r H' I' a)) := by
  refine ⟨all,fun _ _ _ _ => particle_metric_single w kc lp two three all,?_,
    fun _ _ _ _ => particle_metric_hermitian w kc lp two three,
    fun _ _ _ _ _ _ => particle_metric_motion w kc lp two three,
    fun _ => particle_metric_separation w kc lp two three all,?_⟩
  · intro y
    obtain ⟨C',col,unique⟩ := particle_metric_column w kc two three y
    refine ⟨C',col,unique,?_⟩
    intro H' a ph
    refine ⟨particle_metric_reproduce w kc lp two three col,?_⟩
    intro ha
    obtain ⟨b,hb⟩ := all H' C' ph col.1
    have hit := particle_metric_reproduce w kc lp two three col hb
    exact particle_metric_move hb (fun _ _ => Iff.rfl)
      (particle_section_single w kc two three ph.1 hit ha)
  intro I' F pi read scale add move single H' a ph
  have includePair : ∀ J' b, ColumnPair Q e o K r J' I' b → F J' b := by
    intro J' b pair
    have space := particle_power_space w kc lp r
    have proof : PowerSpace Q e o K r J' ∧ F J' b := by
      apply pair (fun J' c => PowerSpace Q e o K r J' ∧ F J' c)
      · exact fun _ _ _ _ col hit star => ⟨col.1,read _ _ _ _ col hit star⟩
      · rintro A' s i j ⟨pa,fa⟩ si
        exact ⟨space.2.1.1 s _ (ad_axis w si) pa,scale _ _ _ _ pa fa si⟩
      · rintro A' B' i j k ⟨pa,fa⟩ ⟨pb,fb⟩ ij
        exact ⟨space.2.1.2 _ _ pa pb,add _ _ _ _ _ pa pb fa fb ij⟩
      rintro A' B' i j ⟨pa,fa⟩ eq ij
      exact ⟨space.2.2.1 _ _ pa eq,move _ _ _ _ pa fa eq ij⟩
    exact proof.2
  refine ⟨?_,includePair H' a⟩
  intro fa
  obtain ⟨b,val⟩ := all H' I' ph pi
  exact particle_metric_move val (fun _ _ => Iff.rfl)
    (single H' b a ph (includePair H' b val) fa)

#print axioms particle_metric_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
