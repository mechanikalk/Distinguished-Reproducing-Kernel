import ParticlePrimitiveRead
import ParticlePrimitivePerp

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

/-- Two successful outputs separate one another on their own labels.
    Each blank set is exactly the line of the other label. A single
    simultaneous action interchanges the two entire graphs. -/
theorem particle_primitive_swap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (basis : PlaneFrame Q e o e u v) (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a) :
    F' u e ∧ F' v o ∧ G' u o ∧ G' v e ∧
    (∀ x, F' x o ↔ ∃ a, am_mul Q e o a v x) ∧
    (∀ x, G' x o ↔ ∃ a, am_mul Q e o a u x) ∧
    (¬ ∃ a, ∀ x b c, F' x b → G' x c → am_mul Q e o a b c) ∧
    ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' u v ∧ R' v u ∧
      ∀ x y, R' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b) := by
  obtain ⟨ne,uu,vv,uv⟩ := basis
  have vu := ap_swap w uv am_star_zero
  have nu := fun h => ne ((ah_anisotropic w uu).mpr h)
  have nv := fun h => ne ((ah_anisotropic w vv).mpr h)
  have fv := (first v o).mpr vu
  have gv := (second v e).mpr vv
  refine ⟨(first u e).mpr uu,fv,(second u o).mpr uv,gv,?_,?_,?_,?_⟩
  · intro x
    exact (first x o).trans (Iff.trans ⟨fun h => ap_swap w h am_star_zero,
      fun h => ap_swap w h am_star_zero⟩ (particle_primitive_perp w nu nv uv x))
  · intro x
    exact (second x o).trans (Iff.trans ⟨fun h => ap_swap w h am_star_zero,
      fun h => ap_swap w h am_star_zero⟩ (particle_primitive_perp w nv nu vu x))
  · rintro ⟨_,mul⟩
    exact ne ((am_zero w (mul v o e fv gv)).mpr (.inr am_refl))
  obtain ⟨R,kr,lr,r,s⟩ := frame_action w kc lp (n:=e) ⟨ne,uu,vv,uv⟩ ⟨ne,vv,uu,vu⟩
  refine ⟨R,kr,lr,r,s,?_⟩
  intro x y xy b
  exact ⟨((first x b).trans (particle_primitive_move w kc lp kr r x y xy b)).trans (second y b).symm,
    ((second x b).trans (particle_primitive_move w kc lp kr s x y xy b)).trans (first y b).symm⟩

#print axioms particle_primitive_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
