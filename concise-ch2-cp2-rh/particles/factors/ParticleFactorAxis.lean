import ParticleDiagonalReturn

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

/-- A unit label whose reading vanishes at the second frame direction
    differs from the first label by a unit phase. The adjoint phase
    then acts on every output, since the label is the second input. -/
theorem particle_factor_axis (w : rw_marked Q e o f M D₀ P)
    (frame : PlaneFrame Q e o e u v)
    (label : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (other : ∀ x a, A' x a ↔ ap_value Q e o x p a)
    (unit : ap_value Q e o p p e) (blank : A' v o) :
    ∃ a, NormAt Q e o a e ∧ SectionRatio Q e o F' A' a := by
  obtain ⟨ne,uu,vv,uv⟩ := frame
  have vu : PlaneFrame Q e o e v u := ⟨ne,vv,uu,ap_swap w uv am_star_zero⟩
  have vp : PlaneFrame Q e o e v p := ⟨ne,vv,unit,(other v o).mp blank⟩
  obtain ⟨s,⟨a,sa,prod⟩,su⟩ := frame_phase w vu vp
  have inv := am_reverse w prod
  refine ⟨a,⟨s,am_star_rev w sa,inv⟩,?_⟩
  intro x b c fb ac
  obtain ⟨d,ab,_⟩ := am_total w (ad_axis w inv) b
  have xp := aq_second w ((label x b).mp fb) sa su ab
  exact am_move w ab am_refl am_refl (ap_unique w xp ((other x c).mp ac))

#print axioms particle_factor_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
