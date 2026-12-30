import BXzRestrict
import BXzForced

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Recover a common multiplier before looking at the signed
    sums. For a positive count the resulting equation and mask
    exist, and every such choice has the stated two invariances. -/
def BXzCore (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ A B E J a b d p, Aligned Q e A → Aligned Q e E →
    ZRational Q e o a → ¬ SameRow Q a o → ZRational Q e o b → ¬ SameRow Q b o →
    Aligned Q e d → IntrinsicSum Q e e p →
    ((BXzTest Q e o A B E J a b d o o ∧ BXzTest Q e o A B E J a b d o e ∧
      BXzTest Q e o A B E J a b d e o ∧ BXzTest Q e o A B E J a b d p o) ↔
      ∃ r c, BXzScale Q e o A B E J r a b c d)) ∧
  (∀ A B E J a b c d t u r s, BXzScale Q e o A B E J r a b c d →
    BXzScale Q e o A B E J s a b t u → SameRow Q r s) ∧
  (∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ r, rc_count Q e o r → ¬ SameRow Q r o →
      (∃ a b c d E J, BXzScale Q e o A B E J r a b c d) ∧
      ∀ a b c d E J, BXzScale Q e o A B E J r a b c d →
        Whole Q e o E ∧ Whole Q e o J ∧
        (∃ t s g, am_mul Q e o d d t ∧ am_mul Q e o t t s ∧ am_mul Q e o s h g ∧
          BUMask Q e o E J g ∧ ¬ SameRow Q g o ∧ CountDvd Q e o r g ∧
          ∀ p, CountPrime Q e o p →
            (CountDvd Q e o p g ↔ CountDvd Q e o p r ∨ CountDvd Q e o p h)) ∧
        ∀ g, BUMask Q e o E J g → BXzAgreement Q e o A B h E J g r) ∧
    ∀ p n, IntrinsicSum Q e e p → rc_count Q e o n →
      ∃ r a b c d E J g, rc_count Q e o r ∧ BXzScale Q e o A B E J r a b c d ∧
        Whole Q e o E ∧ Whole Q e o J ∧ BUMask Q e o E J g ∧ ¬ SameRow Q g o ∧
        BXzAgreement Q e o A B h E J g r ∧ BXzPrefix Q e o E J g n p) ∧
  ∀ n, rc_count Q e o n → (BUBSD Q e o ↔
    ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BACovers Q e o n h → BUClaim Q e o A B h)

theorem bxz_core (w : rw_marked Q e o f M D P) : BXzCore Q e o := by
  refine ⟨fun _ _ _ _ _ _ _ _ => bxz_forced w,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => bxz_single w,?_,fun _ => bxz_restrict w⟩
  intro A B h hA hB mask nh
  refine ⟨?_,fun _ _ => bxz_delay w hA hB mask nh⟩
  intro r hr nr
  refine ⟨bxz_make w hr nr A B,?_⟩
  intro a b c d E J ch
  obtain ⟨hE,hJ,details⟩ := bxz_support w hA hB mask nh ch hr
  exact ⟨hE,hJ,details,fun _ => bxz_compare w hA hB mask nh ch hr⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bxz_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      (BXzCore Q e o) ∧
      hs_member K L (BXzCore Q e o) ∧
      ∃ f M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bxz_core w
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,_,w,kc,lc⟩

#print axioms BXzCore
#print axioms bxz_core
#print axioms bxz_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
