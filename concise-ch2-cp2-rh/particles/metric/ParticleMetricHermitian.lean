import ParticleMetricRight
import ParticleMetricReproduce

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

/-- Conjugacy follows by reducing either representation to its
    measured columns. No choice of coordinates enters the proof. -/
theorem particle_metric_hermitian (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (left : ColumnPair Q e o K r H' I' a)
    (right : ColumnPair Q e o K r I' H' b) : am_star Q e o a b := by
  have rule : PowerSpace Q e o K r I' ∧
      ∀ c, ColumnPair Q e o K r H' I' c → am_star Q e o c b := by
    have space := particle_power_space w kc lp r
    apply right (fun J' v => PowerSpace Q e o K r J' ∧
      ∀ c, ColumnPair Q e o K r H' J' c → am_star Q e o c v)
    · intro y C' u v col hit star
      refine ⟨col.1,?_⟩
      intro c val
      have ph := (particle_metric_member w kc lp val).1
      have other := particle_metric_reproduce w kc lp two three col val
      exact am_star_move w star (particle_section_single w kc two three ph.1 hit other) am_refl
    · rintro J' s u v ⟨pj,eq⟩ su
      have rs := ad_axis w su
      refine ⟨space.2.1.1 s _ rs pj,?_⟩
      intro c val
      obtain ⟨t,_,star,_⟩ := am_star_total w rs
      obtain ⟨d,hd,td⟩ := particle_metric_right_scale w kc pj.1 star val
      exact particle_grade_star_mul w (am_star_rev w star) (eq d hd) td su
    · rintro J' F' u v z ⟨pj,first⟩ ⟨pf,second⟩ uv
      refine ⟨space.2.1.2 _ _ pj pf,?_⟩
      intro c val
      obtain ⟨d,k,hd,hk,dk⟩ := particle_metric_right_sum w kc pj.1 pf.1 val
      exact ap_star_add w (first d hd) (second k hk) dk uv
    rintro J' F' u v ⟨pj,eq⟩ same uv
    refine ⟨space.2.2.1 _ _ pj same,?_⟩
    intro c val
    have rev : Equivalent F' J' := fun x z => (same x z).symm
    exact am_star_move w (eq c (particle_metric_right_move rev val)) am_refl uv
  exact rule.2 a left

/-- Any two expansions against the same section agree as soon as
    a reverse expansion exists. -/
theorem particle_metric_single (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (pi : PowerSpace Q e o K r I')
    (ha : ColumnPair Q e o K r H' I' a)
    (hb : ColumnPair Q e o K r H' I' b) : SameRow Q a b := by
  obtain ⟨c,rev⟩ := all I' H' pi (particle_metric_member w kc lp ha).1
  exact am_star_congr w (am_star_rev w (particle_metric_hermitian w kc lp two three ha rev))
    (am_star_rev w (particle_metric_hermitian w kc lp two three hb rev)) am_refl

#print axioms particle_metric_hermitian
#print axioms particle_metric_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
