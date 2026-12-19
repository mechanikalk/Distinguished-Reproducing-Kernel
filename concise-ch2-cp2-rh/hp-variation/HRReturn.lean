import HREndpoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {U V χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

/-- Every nonempty order admits a driven realization. The source
    comparison holds on every such realization and every measured double. -/
theorem hr_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∃ i, Turn Q e o i) ∧
      ∀ i, Turn Q e o i →
        (∀ q W, HKWord Q e o K L i q W →
          (∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
            (A B : X → X → (α → X) → (α → X) → Prop),
            HNCopy Q e o K L i q W I F ι A B ∧ HRDrive Q e o I F A) ∧
          ∀ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
            (A B : X → X → (α → X) → (α → X) → Prop),
            HNCopy Q e o K L i q W I F ι A B → HRDrive Q e o I F A → HRLaw Q e o K L i q W I F ι A) ∧
        (∀ d z, am_mul Q e o d d z → ∀ q,
          HREndpoint Q e o K L i z q ↔ ProbeTrace Q e o K L i d q o) ∧
        HRExample Q e o K L i
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨turn_exists w,?_⟩
  intro i hi
  refine ⟨?_,?_,hr_example w hi k' l'⟩
  · intro q W word
    exact ⟨hr_copy w hi k' l' word,fun _ _ _ _ _ _ => hr_law w hi k' l'⟩
  intro d z dd q
  exact hr_trace w hi k' l' dd

theorem hr_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧ HRExample Q e o K L i := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨⟨i,hi⟩,law⟩,_⟩ := (hr_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,i,ee,origin,pair,hi,(law i hi).2.2⟩

#print axioms hr_return
#print axioms hr_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
