import ParticleCompositionReturn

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

/-- A single vanishing transverse entry makes the corresponding
    linear reading an eigenvector of the pullback. -/
theorem particle_center_axis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (frame : PlaneFrame Q e o e u v)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (ck : TableAction K R') (blank : ∀ z, R' v z → F' z o) :
    ∃ a, NormAt Q e o a e ∧ MotionGain Q e o R' F' a := by
  obtain ⟨p,pu⟩ := ck.onto u
  obtain ⟨lin,_⟩ := hs_action_linear w kc lp (hs_action_reverse ck)
  have pp := lin (x:=u) (u:=p) (y:=u) (v:=p) pu pu frame.2.1
  have pull : ∀ x y, R' x y → ∀ z, ap_value Q e o x p z ↔ F' y z :=
    fun x y xy z => (particle_primitive_move w kc lp ck pu x y xy z).trans (first y z).symm
  obtain ⟨z,vz⟩ := ck.total v
  obtain ⟨a,unit,ratio⟩ := particle_factor_axis w frame first
    (A':=fun x b => ap_value Q e o x p b) (fun _ _ => Iff.rfl) pp
    ((pull v z vz o).mpr (blank z vz))
  exact ⟨a,unit,fun x y i j xy fi fj => ratio x i j fi ((pull x y xy j).mpr fj)⟩

#print axioms particle_center_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
