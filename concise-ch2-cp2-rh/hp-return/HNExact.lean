import HNRecovery
import HNSame
import HNOrigin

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

/-- The original pair itself belongs to the determined family exactly
    when the original input meets both visibility conditions. -/
theorem hn_exact (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i)
    (word : HKWord Q e o K L i q W) (built : HNBuilt Q e o K L i q W I F ι ν A N) :
    HMEigen Q e o F (A o o) (HMCore Q e o F (A o o) N) h U V ↔
      HKVisible Q e o I ν U ∧ HKEigen Q e o F (A o o) h U V := by
  obtain ⟨fam,needle,keep,seed,_⟩ := id built
  have ready := fam.1
  have idx := ready.1
  have mid := fam.2.1
  refine ⟨hm_visible w ready needle keep seed,?_⟩
  rintro ⟨vis,ev⟩
  have rh := am_star_axis w (hk_full w idx ev).2.2
  obtain ⟨d,ih,_⟩ := am_total w (turn_axis w hi) h
  obtain ⟨a,hh,_⟩ := am_total w rh h
  obtain ⟨z,az,_⟩ := (an_group w).inverse a
  obtain ⟨_,em,ii⟩ := id hi
  have dd := aq_quad w ii hh ih ih (sign_mul w em az)
  have mode := (hk_exact w k' l' fam hi ih rh).mp ⟨U,V,vis,ev⟩
  have live := hn_nonzero w k' l' hi word ih dd mode
  obtain ⟨φ,ρ,mem,axis,head,same,out⟩ := hn_presentation w ready mid vis ev
  have trial := ht_recover w k' l' idx dd hh az mem ⟨ν,mid,head⟩ out
  obtain ⟨_,_,kept⟩ := hn_recover w k' l' hi built dd hh az mode axis trial
  exact hn_shared_output w idx seed.1 live ev kept same

/-- The diagonal comparison holds for every representation of the
    fixed order. When it vanishes the eigenvalue is nonzero. -/
theorem hn_diagonal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i)
    (word : HKWord Q e o K L i q W) (built : HNBuilt Q e o K L i q W I F ι ν A N)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h d) (dd : am_mul Q e o d d z)
    (col : Columns Q e o (Gaussian Q e o i) K L z q u a v g)
    (rep : RepresentsForm Q e o q u a v g (W d)) :
    ((∃ U V, HMEigen Q e o F (A o o) (HMCore Q e o F (A o o) N) h U V) ↔
      Diagonal Q u v g o) ∧ (Diagonal Q u v g o → ¬ SameRow Q h o) := by
  have law := joined_mode_iff w hi k' l' dd (hk_at word d) col rep
  exact ⟨(hn_mode w k' l' hi built rh ih).trans law,
    fun diag => hn_nonzero w k' l' hi word ih dd (law.mpr diag)⟩

#print axioms hn_exact
#print axioms hn_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
