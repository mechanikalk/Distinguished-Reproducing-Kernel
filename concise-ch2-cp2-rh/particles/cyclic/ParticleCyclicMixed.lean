import ParticleCyclicMean
import ParticleCyclicSum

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

/-- The scalar obtained by the orbit comparison equals the mixed
    coefficient in every fitted quadratic. -/
theorem particle_cyclic_mixed (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (total : ∀ H', PowerSpace Q e o K r H' → ∃ a, Aligned Q e a ∧
      ∀ b, CyclicMean Q e o t x y z H' b ↔ SameRow Q b a) :
    ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j := by
  intro H' i j k ph ri rj rk fit a
  obtain ⟨A,hx,l⟩ := fit x e e e o row
  obtain ⟨B,hy,p⟩ := fit y m e n o left
  obtain ⟨C,hz,q⟩ := fit z n e m o right
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,bc⟩ := add B C
  obtain ⟨v,av⟩ := add A u
  have tj := particle_cyclic_sum w two three neg mn ri rj rk l p q bc av
  obtain ⟨b,_,rep⟩ := total H' ph
  have jb := (rep j).mp ⟨A,B,C,u,v,hx,hy,hz,bc,av,tj⟩
  exact ⟨fun hit => am_trans ((rep a).mp hit) (am_rev jb),fun aj => (rep a).mpr (am_trans aj jb)⟩

/-- A unit at any one of the three positions has the same mean. -/
theorem particle_cyclic_values (w : rw_marked Q e o f M D₀ P)
    (td : am_mul Q e o t d e)
    (ux : U' x e) (uy : U' y o) (uz : U' z o) (vx : V' x o) (vy : V' y e) (vz : V' z o)
    (wx : W' x o) (wy : W' y o) (wz : W' z e) :
    CyclicMean Q e o t x y z U' d ∧ CyclicMean Q e o t x y z V' d ∧
      CyclicMean Q e o t x y z W' d := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨⟨e,o,o,o,e,ux,uy,uz,(zero o).1,(zero e).2,td⟩,
    ⟨o,e,o,e,e,vx,vy,vz,(zero e).2,(zero e).1,td⟩,
    ⟨o,o,e,e,e,wx,wy,wz,(zero e).1,(zero e).1,td⟩⟩

#print axioms particle_cyclic_mixed
#print axioms particle_cyclic_values
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
