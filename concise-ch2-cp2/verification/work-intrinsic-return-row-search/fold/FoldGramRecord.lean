import FoldGramIdentity
import SignedReturn
import SignedExactSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis product_axis)
open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {sign : Bool} {A₀ A₁ A₂ : X × X}
variable {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ x' y' z' : X}

/-- This statement applies to every one of the nine matrix entries,
    including the three diagonals used to normalize the determinant. -/
theorem hs_tri_affine (w : rw_marked Q e o f M D P) (sign : Bool) (x y r : X) :
    hs_form Q e o sign (e,x) (e,y) r ↔
      ∃ a b, ap_value Q e o x y a ∧ hs_sign Q o sign a b ∧ IntrinsicSum Q e b r :=
  hs_affine w

/-- A normalized determinant cannot be defined at a null diagonal.
    Conversely the signed identity supplies it without any further
    condition on the remaining entries or the determinant. -/
theorem hs_tri_domain (w : rw_marked Q e o f M D P)
    (h₀ : Aligned Q e A₀.1) (h₁ : Aligned Q e A₁.1) (h₂ : Aligned Q e A₂.1) :
    (∃ θ, hs_tri_det Q e o sign A₀ A₁ A₂ θ) ↔
      (¬ hs_form Q e o sign A₀ A₀ o) ∧ (¬ hs_form Q e o sign A₁ A₁ o) ∧
      ¬ hs_form Q e o sign A₂ A₂ o := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,aa,bb,cc,_,_,_,_,_,_,ab,abc,live,_⟩
    have ni := fun h => live ((am_zero w abc).mpr (.inl h))
    exact ⟨fun h => ni ((am_zero w ab).mpr (.inl (hs_unique w aa h))),
           fun h => ni ((am_zero w ab).mpr (.inr (hs_unique w bb h))),
           fun h => live ((am_zero w abc).mpr (.inr (hs_unique w cc h)))⟩
  rintro ⟨na,nb,nc⟩
  obtain ⟨θ,_,_,_,_,_,_,_,_,_,_,_,_,_,det,_⟩ := hs_tri_identity w h₀ h₁ h₂ na nb nc
  exact ⟨θ,det⟩

/-- One solution records the signed identity for all homogeneous
    triples, both real-part and adjoint formulas, and the recovery
    of the same input from either face. -/
theorem hs_tri_record (input : Concise.ContactInput.datum Q) :
    ∃ e o K L, pure_record K (pure_record L (
      rax_solution Q e K L ∧
      (∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
        Concise.ContactInput.datum R) ∧
      (∀ sign x y r, hs_form Q e o sign (e,x) (e,y) r ↔
        ∃ a b, ap_value Q e o x y a ∧ hs_sign Q o sign a b ∧ IntrinsicSum Q e b r) ∧
      ∀ (sign : Bool) (A₀ A₁ A₂ : X × X),
        Aligned Q e A₀.1 → Aligned Q e A₁.1 → Aligned Q e A₂.1 →
        ¬ hs_form Q e o sign A₀ A₀ o → ¬ hs_form Q e o sign A₁ A₁ o →
        ¬ hs_form Q e o sign A₂ A₂ o →
        ∃ θ q₀ t₀ q₁ t₁ q₂ t₂ α β ρ τ g t h,
          (∀ d, hs_tri_det Q e o sign A₀ A₁ A₂ d ↔ d=θ) ∧
          hs_read Q e o sign A₀.1 A₀.2 A₁.1 A₁.2 q₀ t₀ ∧
          hs_read Q e o sign A₁.1 A₁.2 A₂.1 A₂.2 q₁ t₁ ∧
          hs_read Q e o sign A₂.1 A₂.2 A₀.1 A₀.2 q₂ t₂ ∧
          hs_omega Q e o sign A₀ A₁ A₂ α ∧ am_star Q e o α β ∧
          IntrinsicSum Q α β τ ∧ am_star Q e o ρ ρ ∧ IntrinsicSum Q ρ ρ τ ∧
          (∀ u, Aligned Q e u → IntrinsicSum Q u u τ → SameRow Q ρ u) ∧
          IntrinsicSum Q t₁ t₀ g ∧ IntrinsicSum Q t₂ g t ∧
          IntrinsicSum Q e τ h ∧ IntrinsicSum Q t θ h)) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp input
  obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨e,o,K,L,(au_both (rax_solution_iff.mp s)).mpr
    ⟨s,fun R side => (hs_exact_decode s pin R side).2.2,hs_tri_affine w,?_⟩⟩
  intro sign A₀ A₁ A₂ h₀ h₁ h₂ na nb nc
  obtain ⟨θ,q₀,t₀,q₁,t₁,q₂,t₂,α,β,ρ,τ,g,t,h,det,rest⟩ :=
    hs_tri_identity w h₀ h₁ h₂ na nb nc
  exact ⟨θ,q₀,t₀,q₁,t₁,q₂,t₂,α,β,ρ,τ,g,t,h,
    fun d => ⟨fun alt => hs_tri_unique w pin alt det,fun eq => eq.symm ▸ det⟩,rest⟩

#print axioms hs_tri_affine
#print axioms hs_tri_domain
#print axioms hs_tri_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
