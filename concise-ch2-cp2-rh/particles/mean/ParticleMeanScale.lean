import ParticleRephaseReturn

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

/-- Two successive multipliers act by their product, on every
    section graph, including the zero graph. -/
theorem particle_mean_scale (w : rw_marked Q e o f M D₀ P)
    (rb : Aligned Q e b) (ab : am_mul Q e o a b c) (H' : X → X → Prop) :
    Equivalent (SectionScale Q e o a (SectionScale Q e o b H')) (SectionScale Q e o c H') := by
  intro x y
  constructor
  · rintro ⟨v,⟨i,xi,bi⟩,av⟩
    exact ⟨i,xi,am_compose w ab bi av⟩
  rintro ⟨i,xi,ci⟩
  obtain ⟨v,bi,_⟩ := am_total w rb i
  exact ⟨v,⟨i,xi,bi⟩,particle_reassociate w ab bi ci⟩

theorem particle_mean_identity (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H') :
    Equivalent (SectionScale Q e o e H') H' := by
  intro x y
  constructor
  · rintro ⟨a,xa,ea⟩
    exact particle_section_rows w kc ph.1 xa (am_congr w am_one_left ea am_refl am_refl)
  exact fun xy => ⟨_,xy,am_one_left⟩

/-- Equivalent input sections define the same graph of outputs. -/
theorem particle_mean_area {e o f : X} {Q : X → X → Prop} (eq : Equivalent H' I') :
    Equivalent (AreaOutput Q e o f H') (AreaOutput Q e o f I') := by
  intro x u
  constructor
  · intro hit y
    obtain ⟨z,a,b,c,d,p,xy,xa,yb,zc,rest⟩ := hit y
    exact ⟨z,a,b,c,d,p,xy,(eq x a).mp xa,(eq y b).mp yb,(eq z c).mp zc,rest⟩
  intro hit y
  obtain ⟨z,a,b,c,d,p,xy,xa,yb,zc,rest⟩ := hit y
  exact ⟨z,a,b,c,d,p,xy,(eq x a).mpr xa,(eq y b).mpr yb,(eq z c).mpr zc,rest⟩

#print axioms particle_mean_scale
#print axioms particle_mean_identity
#print axioms particle_mean_area
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
