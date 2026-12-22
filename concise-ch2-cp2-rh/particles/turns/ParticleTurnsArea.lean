import ParticleClosureReturn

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

/-- A quadratic area output whose second step reverses each row
    preserves signed area on every pair of inputs. -/
theorem particle_turns_area (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H')
    (square : ∀ x y z, AreaOutput Q e o f H' x y →
      AreaOutput Q e o f H' y z → IntrinsicSum Q x z o) :
    ∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
      wa Q e f o x y a → wa Q e f o u v a := by
  intro x y u v a xu yv xy
  obtain ⟨z,vz,_⟩ := particle_area_total w kc two three ph v
  obtain ⟨_,ab,_⟩ := (an_group w).inverse a
  have zx := wa_scale w (wa_flip w xy ab) (sign_mul w neg (square y v z yv vz))
    (sign_mul w neg (an_swap w ab))
  exact particle_closure_polar w kc two three ph vz xu zx

theorem particle_turns_det (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H')
    (area : ∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
      wa Q e f o x y a → wa Q e f o u v a) :
    PlaneDet Q e o f (AreaOutput Q e o f H') e := by
  obtain ⟨u,eu,_⟩ := particle_area_total w kc two three ph e
  obtain ⟨v,fv,_⟩ := particle_area_total w kc two three ph f
  exact ⟨u,v,eu,fv,area e f u v e eu fv (wa_unit w)⟩

#print axioms particle_turns_area
#print axioms particle_turns_det
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
