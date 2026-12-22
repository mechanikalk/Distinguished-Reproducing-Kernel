import ParticleFactorDivide
import ParticleFactorNormalize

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

/-- A unit zero exists for every quadratic. Move it to the second
    axis, divide there and return both labels by the same motion.
    No factorization or preferred frame is required as input. -/
theorem particle_factor_all (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    ∃ F' G' T' a, (∃ A', PairResolution Q e o F' A') ∧ (∃ B', PairResolution Q e o G' B') ∧
      PowerSpace Q e o K r T' ∧ SectionProduct Q e o F' G' T' ∧
      (¬ SameRow Q a o) ∧ SectionRatio Q e o H' T' a := by
  obtain ⟨p,pp,hp⟩ := particle_product_zero w kc two three ph
  have base := particle_primitive_basis w
  obtain ⟨R',ck,cl,fp⟩ := (particle_primitive_orbit w kc lp base.2.2.1 pp).mpr am_refl
  obtain ⟨U',pu,pull⟩ := particle_space_pull (particle_power_space w kc lp r) ck cl ph
  obtain ⟨z,div⟩ := particle_factor_divide w kc two three pu ((pull f p o fp).mpr hp)
  obtain ⟨u,eu⟩ := ck.total e
  obtain ⟨v,zv⟩ := ck.total z
  have unit := (hs_action_linear w kc lp ck).1 eu eu base.2.1
  refine particle_factor_normalize w kc lp two three (v:=v) unit ph.1 live ?_
  intro x a b c xa xb xc
  obtain ⟨y,yx⟩ := ck.onto x
  exact div y a b c ((particle_primitive_move w kc lp ck eu y x yx a).mpr xa)
    ((particle_primitive_move w kc lp ck zv y x yx b).mpr xb) ((pull y x c yx).mpr xc)

#print axioms particle_factor_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
