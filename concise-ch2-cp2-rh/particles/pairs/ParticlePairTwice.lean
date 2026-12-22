import ParticlePairStep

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

/-- A scalar response to a half-step determines one to the turn. -/
theorem particle_pair_twice (w : rw_marked Q e o f M D₀ P)
    (hh : am_mul Q e o h h i) (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (half : ∃ a, SectionGain Q e o H' h a) :
    ∃ b, SectionGain Q e o H' i b := by
  obtain ⟨a,gain⟩ := half
  obtain ⟨u,z,hu,_⟩ := live
  obtain ⟨v,uv,_⟩ := am_total w (ad_axis w hh) u
  obtain ⟨_,az,_⟩ := gain u v z uv hu
  obtain ⟨b,aa,_⟩ := am_total w (ad_axis w az) a
  refine ⟨b,?_⟩
  intro x y p xy hx
  obtain ⟨m,xm,_⟩ := am_total w (ad_axis w hh) x
  have my := particle_reassociate w hh xm xy
  obtain ⟨q,pq,hq⟩ := gain x m p xm hx
  obtain ⟨c,qc,hc⟩ := gain m y q my hq
  exact ⟨c,am_compose w aa pq qc,hc⟩

theorem particle_pair_chain (w : rw_marked Q e o f M D₀ P)
    (hh : am_mul Q e o h h i)
    (first : ∀ x y, S' x y ↔ ∃ z, R' x z ∧ am_mul Q e o h z y)
    (second : ∀ x y, T' x y ↔ ∃ z, S' x z ∧ am_mul Q e o h z y) :
    ∀ x y, T' x y ↔ ∃ z, R' x z ∧ am_mul Q e o i z y := by
  intro x y
  constructor
  · intro xy
    obtain ⟨v,xv,vy⟩ := (second x y).mp xy
    obtain ⟨u,xu,uv⟩ := (first x v).mp xv
    exact ⟨u,xu,am_compose w hh uv vy⟩
  rintro ⟨u,xu,uy⟩
  obtain ⟨v,uv,_⟩ := am_total w (ad_axis w hh) u
  exact (second x y).mpr ⟨v,(first x v).mpr ⟨u,xu,uv⟩,particle_reassociate w hh uv uy⟩

#print axioms particle_pair_twice
#print axioms particle_pair_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
