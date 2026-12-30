import HVFound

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

variable {U V H G Y Z J R₀ R₁ : X}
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

variable {χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

/-- The order supplies a single comparison for every pair of shifts
    before a zero is requested. At each zero the coefficient of the
    original arithmetic walk agrees with the measured variation. -/
theorem hv_return (given : (∃ x y, Q x y) ∧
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
        (∀ q C, HVSequence Q e o i q C → HVArithmetic Q e o C ∧
          ((q = e ∧ C = HVId e o) ∨
           ∃ (W : X → X → X → (X → X → X → Prop) → Prop)
             (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
             (A B : X → X → (α → X) → (α → X) → Prop),
             HVCopy Q e o K L i q C W I F ι A B) ∧
          ∀ (W : X → X → X → (X → X → X → Prop) → Prop)
            (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
            (A B : X → X → (α → X) → (α → X) → Prop),
            HVCopy Q e o K L i q C W I F ι A B → HVLaw Q e o K L i q C W I F ι A) ∧
        (∀ z q c t, HVCoefficient Q e o i z q c t ↔
          ∃ C, HVSequence Q e o i q C ∧ HVAt Q C z z c t) ∧
        (∀ d z, am_mul Q e o d d z → ∀ q c,
          ProbeTrace Q e o K L i d q c ↔ ∃ t, HVCoefficient Q e o i z q c t) ∧
        (∀ z, Aligned Q e z → ∀ q t, HVCoefficient Q e o i z q o t →
          am_star Q e o z z ∧ ¬ SameRow Q t o) ∧
        (∀ h d z, Aligned Q e h → am_mul Q e o i h d → am_mul Q e o d d z → ∀ q t,
          HVCoefficient Q e o i z q o t ↔ HVFound Q e o K L i q h z t) ∧
        HVExample Q e o K L i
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
  refine ⟨?_,?_,fun _ _ dd _ _ => hv_trace w hi k' l' dd,
    fun _ rz _ _ => hv_live w hi k' l' rz,
    fun _ _ _ rh ih dd _ _ => hv_found w hi k' l' rh ih dd,hv_example w hi k' l'⟩
  · intro q C seq
    exact ⟨hv_arithmetic w seq,hv_copy w hi k' l' seq,
      fun _ _ _ _ _ _ _ => hv_law w hi k' l' seq⟩
  intro z q c t
  refine ⟨hv_order,?_⟩
  rintro ⟨C,seq,val⟩
  exact hv_at seq val

theorem hv_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧ HVExample Q e o K L i := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨⟨i,hi⟩,law⟩,_⟩ := (hv_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,i,ee,origin,pair,hi,(law i hi).2.2.2.2.2⟩

#print axioms hv_return
#print axioms hv_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
