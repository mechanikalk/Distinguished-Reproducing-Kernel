import ThermalBlankReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Two consecutive evaluations realize absence, uniqueness and
    splitting on the very same pair of selected tables. -/
theorem thermal_blank_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
        (V' W' : X → Prop) (t b : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      RetentionAfter Q e o K L (SameRow Q o) e V' ∧ RetentionAfter Q e o K L V' e W' ∧
      SingleBlank Q e o L V' t ∧ SplitBlank Q e o L W' t ∧
      SingleBlank Q e o L W' b ∧ ro_less Q e o b t ∧ ¬ ∃ z, BlankOn Q e o L V' b z := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_blank_return (polar_recover sol ee)).2 e ee
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ce,ne,existsRun,all⟩ := part
  obtain ⟨V',run⟩ := existsRun e ce (SameRow Q o)
  obtain ⟨W',next⟩ := existsRun e ce V'
  obtain ⟨_,_,_,_,_,t,_,_,_,_,_,_,_,_,_,one,_,_,_,_,_,_,_,_,_,_,_,_,_,_,later,_⟩ :=
    all e V' ne run
  obtain ⟨split,b,single,bt,none⟩ := later e W' ne next
  exact ⟨X,Q,e,o,K,L,V',W',t,b,ee,origin,solution,run,next,(one t).mpr am_refl,
    split,single,bt,none⟩

#print axioms thermal_blank_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
