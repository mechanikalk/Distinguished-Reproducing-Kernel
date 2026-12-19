import HMPrime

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


variable {U V Y Z N O B₀ B₁ C₀ C₁ : (X × (α → X)) × (X × (α → X))}
variable {ν : α}

/-- A unit test at the shared vertex determines a family of states
    and a total action. Every eigenstate in this family is visible and
    gives a trace zero. The prime comparison works in both directions. -/
theorem hm_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∃ i, Turn Q e o i) ∧
      (∀ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
         (R : (α → X) → (α → X) → Prop), IndexSum Q o I F →
         (∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) →
         ∀ N, HOSpace Q e o F R N → HMLaw Q e o I F R N) ∧
      ∀ i, Turn Q e o i →
        (∀ q W, HKWord Q e o K L i q W →
          (∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
            (A : X → X → (α → X) → (α → X) → Prop),
            HKFamily Q e o K L W I F ι ν A ∧ HKLaw Q e o I F (A o o) ∧
            HMNeedle Q e o I F ι ∧ HMKeep Q e o I A ∧
            ∃ N, HMProbe Q e o I F (A o o) ν N) ∧
          ∀ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
            (A : X → X → (α → X) → (α → X) → Prop),
            HKFamily Q e o K L W I F ι ν A → HMNeedle Q e o I F ι → HMKeep Q e o I A →
            ∀ N, HMProbe Q e o I F (A o o) ν N →
            HMLaw Q e o I F (A o o) N ∧
            (∀ O, HMProbe Q e o I F (A o o) ν O → HKSame Q e o I N O) ∧
            (∀ U, HMCore Q e o F (A o o) N U → HMAxis Q e o I U.1) ∧
            ∀ h U V, HMEigen Q e o F (A o o) (HMCore Q e o F (A o o) N) h U V →
              HKVisible Q e o I ν U ∧ HKEigen Q e o F (A o o) h U V ∧
              ∃ d z, am_mul Q e o i h d ∧ am_mul Q e o d d z ∧ ProbeTrace Q e o K L i d q o ∧
                (∃ a b c g, Columns Q e o (Gaussian Q e o i) K L z q a b c g ∧
                  RepresentsForm Q e o q a b c g (W d)) ∧
                ∀ a b c g, Columns Q e o (Gaussian Q e o i) K L z q a b c g →
                  RepresentsForm Q e o q a b c g (W d) → Diagonal Q a c g o) ∧
        (∀ p n q, PrimeEquation Q e o i p → NormAt Q e o p n → IntrinsicSum Q e n q →
          HMPrime Q e o K L i p n q) ∧ HMExample Q e o K L i
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨turn_exists w,fun _ _ _ _ idx total _ => hm_law w idx total,?_⟩
  intro i hi
  refine ⟨?_,fun _ _ _ => hm_prime w k' l' hi,hm_example w k' l' hi⟩
  intro q W word
  refine ⟨hm_family w k' l' word,?_⟩
  intro α I F ι ν A fam needle keep N seed
  have idx := fam.1.1
  refine ⟨hm_law w idx (hk_total w fam.1) seed.1,fun _ => hm_probe_unique w idx seed,
    fun _ => hm_core_axis w fam.1 needle keep seed,?_⟩
  intro h U V ev
  have pair := hm_visible w fam.1 needle keep seed ev
  have rh := am_star_axis w (hk_full w idx pair.2).2.2
  obtain ⟨d,ih,_⟩ := am_total w (turn_axis w hi) h
  obtain ⟨z,dd,_⟩ := am_total w (am_closed w ih rh) d
  exact ⟨pair.1,pair.2,d,z,ih,dd,(hk_trace w k' l' hi rh ih).mp
    ⟨W,α,I,F,ι,ν,A,word,fam,U,V,pair⟩,columns_of_string w hi k' l' dd (hk_at word d),
    fun _ _ _ _ => hm_diagonal w k' l' hi word fam needle keep seed ev ih dd⟩

theorem hm_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧ HMExample Q e o K L i := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨⟨i,hi⟩,_,law⟩,_⟩ := (hm_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,i,ee,origin,pair,hi,(law i hi).2.2⟩

#print axioms hm_return
#print axioms hm_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
