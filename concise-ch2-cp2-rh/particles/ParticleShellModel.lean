import ParticleShell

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

/-- On the unit shell the radial label is nonblank and unique,
    and its terminal flux equation has a live incoming coefficient. -/
theorem particle_shell_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (k c l x t d u : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ ¬ SameRow Q e o ∧
      ProjectionCensus Q e o e k c ∧ IntrinsicSum Q l e c ∧
      ap_value Q e o x x e ∧ ShellRow Q e o K L x k t d c u ∧
      Critical Q e o t ∧ ¬ SameRow Q l o ∧ ZFlux Q e o l e k e o ∧
      ∀ z, ZFlux Q e o z e k e o ↔ SameRow Q z l := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,⟨ce,ne,each⟩,_⟩ := (particle_shell_return (polar_recover sol ee)).2 e ee
  obtain ⟨k,c,l,x,t,_,d,u,_,census,le,_,_,xx,row,_,_,_,_,_,line,zero,_,last,detect,only,_⟩ := each e ce
  exact ⟨X,Q,e,o,K,L,k,c,l,x,t,d,u,ee,origin,solution,ne,census,le,xx,row,
    line.mpr am_refl,fun lo => ne (zero.mp lo),last,fun z => (detect z e ne).trans (only z)⟩

#print axioms particle_shell_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
