import ParticleTogetherPull
import ParticleTogetherRows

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Each nonzero first argument has a live observation. Move its
    normalized representative to the first row, with no choice of
    normalization or motion left in the conclusion. -/
theorem particle_together_point (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (rows : ∀ Φ, Coupling Q e o t K Φ → (∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
      (∀ x, Φ x x o) → (∃ y a, Φ e y a ∧ ¬ SameRow Q a o) ∧ (∃ y b, Φ f y b ∧ ¬ SameRow Q b o))
    (c : Coupling Q e o t K Φ) (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) (blank : ∀ x, Φ x x o)
    (x : X) (nx : ¬ SameRow Q x o) : ∃ y z, Φ x y z ∧ ¬ SameRow Q z o := by
  obtain ⟨u,d,uu,dx⟩ := particle_product_unit_label w nx
  obtain ⟨T',kt,_,eu⟩ := (particle_primitive_orbit w kc lp (particle_primitive_basis w).2.1 uu).mpr am_refl
  obtain ⟨Ψ,ok,move,_⟩ := particle_together_pull w kc lp select kt c
  have pass := particle_together_move (o:=o) (Q:=Q) kt move
  obtain ⟨v,a,hit,nz⟩ := (rows Ψ ok (pass.2.mpr live) (pass.1.mpr blank)).1
  obtain ⟨y,vy⟩ := kt.total v
  have ua := (move e v u y eu vy a).mp hit
  obtain ⟨l,read⟩ := (particle_primitive_label w kc two three).mp (((select Φ).mp c).1 y)
  obtain ⟨b,xb,_⟩ := ap_total w x l
  refine ⟨y,b,(read x b).mpr xb,?_⟩
  intro bo
  have uo := ap_linear w (ap_compat w xb am_refl am_refl bo) dx (am_zero_right w (ad_axis w dx))
  exact nz (ap_unique w ((read u a).mp ua) uo)

#print axioms particle_together_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
