import HNExample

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

variable {γ : Type} {Λ : γ → Prop} {δ : γ → γ}
variable {U₀ V₀ Y₀ Z₀ P₀ R₀ T₀ S₀ U₁ V₁ Y₁ Z₁ P₁ R₁ T₁ S₁ U₂ V₂ Y₂ Z₂ : γ → X → Prop}
variable {L₀ L₁ : (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop}
variable {𝒞 : (γ → X → Prop) → Prop}

/-- For each nonempty order one action and one unit reading work
    at every value. Restriction captures the exact original pairs.
    Taking all orders gives the original endpoint zero comparison. -/
theorem hn_return (given : (∃ x y, Q x y) ∧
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
          (∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
            (A : X → X → (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))),
            HNBuilt Q e o K L i q W I F ι ν A N) ∧
          ∀ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
            (A : X → X → (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))),
            HNBuilt Q e o K L i q W I F ι ν A N →
            HMLaw Q e o I F (A o o) N ∧
            (∀ h U V, HMEigen Q e o F (A o o) (HMCore Q e o F (A o o) N) h U V ↔
              HKVisible Q e o I ν U ∧ HKEigen Q e o F (A o o) h U V) ∧
            (∀ h U V, HMEigen Q e o F (A o o) (HMCore Q e o F (A o o) N) h U V →
              ¬ SameRow Q h o ∧ am_star Q e o h h ∧
              ∃ d c v t s a, am_mul Q e o i h d ∧ IntrinsicSum Q c c e ∧ IntrinsicSum Q v v h ∧
                am_star Q e o v v ∧ am_mul Q e o i v t ∧ IntrinsicSum Q c t s ∧
                Aligned Q e s ∧ am_star Q e o s a ∧ IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
                ∀ u, IntrinsicSum Q u u h → SameRow Q u v) ∧
            ∀ h d z, Aligned Q e h → am_mul Q e o i h d → am_mul Q e o d d z →
              (∃ u a v g, Columns Q e o (Gaussian Q e o i) K L z q u a v g ∧
                RepresentsForm Q e o q u a v g (W d)) ∧
              ∀ u a v g, Columns Q e o (Gaussian Q e o i) K L z q u a v g →
                RepresentsForm Q e o q u a v g (W d) →
                ((∃ U V, HMEigen Q e o F (A o o) (HMCore Q e o F (A o o) N) h U V) ↔
                  Diagonal Q u v g o) ∧ (Diagonal Q u v g o → ¬ SameRow Q h o)) ∧
        (∀ q h d, Aligned Q e h → am_mul Q e o i h d →
          (HNEndpoint Q e o K L i q h ↔ ProbeTrace Q e o K L i d q o)) ∧ HNExample Q e o K L i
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
  refine ⟨?_,fun _ _ _ => hn_trace w k' l' hi,hn_example w k' l' hi⟩
  intro q W word
  refine ⟨hn_family w k' l' hi word,?_⟩
  intro α I F ι ν A N built
  have idx := built.1.1.1
  refine ⟨hm_law w idx (hk_total w built.1.1) built.2.2.2.1.1,
    fun _ _ _ => hn_exact w k' l' hi word built,?_,?_⟩
  · intro h U V ev
    obtain ⟨_,_,real,d,c,v,t,s,a,ih,rest⟩ := hk_centered w idx hi (hm_full w idx ev)
    have rh := am_star_axis w real
    obtain ⟨_,dd,_⟩ := am_total w (am_closed w ih rh) d
    have mode := (hn_mode w k' l' hi built rh ih).mp ⟨U,V,ev⟩
    exact ⟨hn_nonzero w k' l' hi word ih dd mode,real,d,c,v,t,s,a,ih,rest⟩
  intro h d z rh ih dd
  exact ⟨columns_of_string w hi k' l' dd (hk_at word d),
    fun _ _ _ _ => hn_diagonal w k' l' hi word built rh ih dd⟩

theorem hn_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧ HNExample Q e o K L i := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨⟨i,hi⟩,law⟩,_⟩ := (hn_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,i,ee,origin,pair,hi,(law i hi).2.2⟩

#print axioms hn_return
#print axioms hn_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
