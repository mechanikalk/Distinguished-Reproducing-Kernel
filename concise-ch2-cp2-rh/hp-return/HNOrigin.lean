import HMReturn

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

/-- At a blank square both companion readings stay at the unit.
    This conclusion concerns rows even if the names are different. -/
theorem hn_origin (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i)
    (col : Columns Q e o (Gaussian Q e o i) K L z q u h v g)
    (zero : SameRow Q z o) (diag : Diagonal Q u v g t) :
    ∃ d, ro_positive Q e o d ∧ IntrinsicSum Q d e t ∧ ¬ SameRow Q t o := by
  have fixed : ∀ {n x j y k}, NormStep Q e o z n x j y k →
      SameRow Q j e → SameRow Q k e := by
    rintro n x j y k ⟨_,_,zx,sum,_⟩ je
    exact am_trans (am_rev ((rc_add_zero w ((am_zero w zx).mpr (.inl zero))).mp sum)) je
  have both := col (fun _ _ h _ g => SameRow Q h e ∧ SameRow Q g e)
    ⟨am_refl,am_refl⟩ (fun _ _ _ _ _ _ _ _ _ _ _ ih _ one two =>
      ⟨fixed one ih.1,fixed two ih.2⟩)
  obtain ⟨ru,_,rv,_,_,d,positive,a,b,ug,vh,area⟩ := weak_columns_area w hi k' l' col
  have vd := (ag_rows w (am_congr w vh (am_one_right w rv) am_refl both.1) am_refl
    (am_congr w ug (am_one_right w ru) am_refl both.2)).mp area
  obtain ⟨c,cg,tc⟩ := diag
  have de := az_difference w vd (an_swap w tc) ((ag_rows w am_refl both.2 am_refl).mp cg)
  refine ⟨d,positive,de,?_⟩
  intro to'
  exact positive.2 (ro_proper w positive.1 (ro_unit w).1 ((ag_rows w am_refl am_refl to').mp de)).1

theorem hn_nonzero (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i)
    (word : HKWord Q e o K L i q W) (ih : am_mul Q e o i h d) (dd : am_mul Q e o d d z)
    (mode : JoinedMode Q e o (W d)) : ¬ SameRow Q h o := by
  intro ho
  have blank := (am_zero w dd).mpr (.inl ((am_zero w ih).mpr (.inr ho)))
  have path := hk_at word d
  obtain ⟨_,_,_,_,col,rep⟩ := columns_of_string w hi k' l' dd path
  have diag := (joined_mode_iff w hi k' l' dd path col rep).mp mode
  obtain ⟨_,_,_,live⟩ := hn_origin w k' l' hi col blank diag
  exact live am_refl

#print axioms hn_origin
#print axioms hn_nonzero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
