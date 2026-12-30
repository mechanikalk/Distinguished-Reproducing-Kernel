import ParticleTurnsAction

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

/-- The same motion transports the quadratic, the area output and
    both arguments of the pairing. Hence the next output in the
    cycle preserves the two tables as well. -/
theorem particle_turns_cycle (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S') (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v a, R' x u → R' y v → wa Q e f o x y a → wa Q e f o u v a)
    (pi : PowerSpace Q e o K r I') (ih : SectionMove R' I' H')
    (act : TableAction K (AreaOutput Q e o f H')) :
    TableAction K (AreaOutput Q e o f I') ∧ TableAction L (AreaOutput Q e o f I') := by
  apply particle_turns_action w kc lp two three pi
  intro x y u v a xu yv xy
  obtain ⟨i,xi⟩ := ck.total x
  obtain ⟨j,yj⟩ := ck.total y
  obtain ⟨p,up⟩ := ck.total u
  obtain ⟨q,vq⟩ := ck.total v
  have ip := particle_closure_move w kc lp ck dk inv area ih xi up xu
  have jq := particle_closure_move w kc lp ck dk inv area ih yj vq yv
  have ij := (hs_action_linear w kc lp ck).1 xi yj xy
  exact (particle_primitive_move w kc lp ck vq u p up a).mpr
    ((hs_action_linear w kc lp act).1 ip jq ij)

#print axioms particle_turns_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
