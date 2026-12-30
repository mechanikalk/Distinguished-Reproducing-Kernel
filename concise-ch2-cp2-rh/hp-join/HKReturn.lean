import HKExample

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

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

/-- All finite orders. The graph and its full adjoint are supplied
    before testing any value. Visibility is required only for the
    comparison to the original arithmetic trace. -/
theorem hk_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∃ i, Turn Q e o i) ∧ ∀ i, Turn Q e o i →
        (∀ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F →
          ∀ h U V, HKEigen Q e o F R h U V →
            HTEigen Q e o F R h U V ∧ HKNext Q e o F R U V ∧ am_star Q e o h h ∧
            ∃ d c v t s a, am_mul Q e o i h d ∧ IntrinsicSum Q c c e ∧ IntrinsicSum Q v v h ∧
              am_star Q e o v v ∧ am_mul Q e o i v t ∧ IntrinsicSum Q c t s ∧
              Aligned Q e s ∧ am_star Q e o s a ∧ IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
              ∀ u, IntrinsicSum Q u u h → SameRow Q u v) ∧
        (∀ q W, HKWord Q e o K L i q W →
          (∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
            (A : X → X → (α → X) → (α → X) → Prop),
            HKFamily Q e o K L W I F ι ν A ∧ HKLaw Q e o I F (A o o)) ∧
          ∀ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
            (A : X → X → (α → X) → (α → X) → Prop),
            HKFamily Q e o K L W I F ι ν A →
            HKLaw Q e o I F (A o o) ∧
            (∀ Z, HOSeen Q e o F (fun φ => ∃ ρ, A o o φ ρ) Z ↔ am_mul Q e o Z.1 (Z.2 ι) o) ∧
            ∀ h d z, Aligned Q e h → am_mul Q e o i h d → am_mul Q e o d d z →
              (HKValue Q e o I F ν (A o o) h ↔ JoinedMode Q e o (W d)) ∧
              (∃ u a v g, Columns Q e o (Gaussian Q e o i) K L z q u a v g ∧
                RepresentsForm Q e o q u a v g (W d)) ∧
              ∀ u a v g, Columns Q e o (Gaussian Q e o i) K L z q u a v g →
                RepresentsForm Q e o q u a v g (W d) →
                (HKValue Q e o I F ν (A o o) h ↔ Diagonal Q u v g o)) ∧
        (∀ q h d, Aligned Q e h → am_mul Q e o i h d →
          (HKEndpoint Q e o K L i q h ↔ ProbeTrace Q e o K L i d q o)) ∧
        (∀ p h, PrimeEquation Q e o i p → Aligned Q e h → HKEndpoint Q e o K L i p h →
          ∀ a x, rpow_at Q e o p a x → (HKEndpoint Q e o K L i x h ↔
            ∃ k b, rc_count Q e o k ∧ IntrinsicSum Q k k b ∧ IntrinsicSum Q b e a)) ∧
        HKExample Q e o K L i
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
  refine ⟨fun _ _ _ _ idx _ _ _ => hk_centered w idx hi,?_,
    fun _ _ _ => hk_trace w k' l' hi,fun _ _ hp rh val _ _ => hk_pattern w k' l' hi hp rh val,
    hk_example w k' l' hi⟩
  intro q W word
  refine ⟨hk_family w k' l' word,?_⟩
  intro α I F ι ν A fam
  obtain ⟨idx,_,head,fill,spike,_⟩ := fam.1
  refine ⟨hk_law w fam.1,fun _ => hk_input w idx head spike fill,?_⟩
  intro h d z rh ih dd
  exact ⟨hk_exact w k' l' fam hi ih rh,columns_of_string w hi k' l' dd (hk_at word d),
    fun _ _ _ _ => hk_diagonal w k' l' hi word fam rh ih dd⟩

/-- One closed solution realizes the two signs at the norm-two prime
    and its cube, together with both exclusions at the square. -/
theorem hk_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧ HKExample Q e o K L i := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨⟨i,hi⟩,law⟩,_⟩ := (hk_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,i,ee,origin,pair,hi,(law i hi).2.2.2.2⟩

#print axioms hk_return
#print axioms hk_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
