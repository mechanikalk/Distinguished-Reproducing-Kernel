import ParticleMetricPair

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

/-- The left section stays quadratic and the value stays on the
    scalar axis through each operation generating a column pairing. -/
theorem particle_metric_member (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (value : ColumnPair Q e o K r H' I' a) :
    PowerSpace Q e o K r H' ∧ Aligned Q e a := by
  have space := particle_power_space w kc lp r
  refine value (fun F' b => PowerSpace Q e o K r F' ∧ Aligned Q e b) ?_ ?_ ?_ ?_
  · intro y C' b c col _ star
    exact ⟨col.1,am_star_axis w (am_star_rev w star)⟩
  · rintro F' s b c ⟨pf,rb⟩ sb
    exact ⟨space.2.1.1 s F' (ad_axis w sb) pf,am_closed w sb rb⟩
  · rintro F' G' b c d ⟨pf,rb⟩ ⟨pg,rc⟩ bc
    exact ⟨space.2.1.2 F' G' pf pg,an_sum_axis w rb rc bc⟩
  rintro F' G' b c ⟨pf,rb⟩ eq bc
  exact ⟨space.2.2.1 F' G' pf eq,ad_axis w (am_move w (am_one_right w rb) bc am_refl am_refl)⟩

/-- Pairing with the column at y evaluates the first section at y.
    Conjugate symmetry supplies the initial column comparison. -/
theorem particle_metric_reproduce (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (col : QuadraticColumn Q e o K r y I') (value : ColumnPair Q e o K r H' I' a) :
    H' y a := by
  have space := particle_power_space w kc lp r
  refine (value (fun F' b => PowerSpace Q e o K r F' ∧ F' y b) ?_ ?_ ?_ ?_).2
  · intro x C' b c other hit star
    obtain ⟨d,hd⟩ := (particle_span w kc two three other.1.1 y).1
    have bd := particle_metric_conjugate w kc two three col other hit hd
    exact ⟨other.1,particle_section_rows w kc other.1.1 hd (am_star_congr w bd star am_refl)⟩
  · rintro F' s b c ⟨pf,hb⟩ sb
    exact ⟨space.2.1.1 s F' (ad_axis w sb) pf,b,hb,sb⟩
  · rintro F' G' b c d ⟨pf,hb⟩ ⟨pg,hc⟩ bc
    exact ⟨space.2.1.2 F' G' pf pg,b,c,hb,hc,bc⟩
  rintro F' G' b c ⟨pf,hb⟩ eq bc
  exact ⟨space.2.2.1 F' G' pf eq,(eq y c).mp (particle_section_rows w kc pf.1 hb bc)⟩

#print axioms particle_metric_member
#print axioms particle_metric_reproduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
