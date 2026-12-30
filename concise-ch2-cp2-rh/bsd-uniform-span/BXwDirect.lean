import BXwRank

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

/-- One pole test from the mask for all earlier families, challenges,
    observation layers and sizes. The second clause uses the actual
    earlier chain even when it can no longer be enlarged. -/
def BXwCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∃ d, IntrinsicSum Q e e d ∧ CountPrime Q e o d ∧
      (∀ C x, BUClosed Q e o A B C → BULive Q e o A B x →
        ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
          (BUFree Q e o A B C x ↔ BXwRoom Q e o A B h d C x) ∧
          (BXwRoom Q e o A B h d C x ↔ BXwOne Q e o A B h d i G C x)) ∧
      (∀ j C, BUChain Q e o A B j C → ¬ SameRow Q j o → ∀ a, rc_count Q e o a →
        ∃ s F, rc_count Q e o s ∧ BCuList Q e o A B a F ∧
          (∀ x t, F x t → BCeGate Q e o d s x t ∧ C x) ∧
          BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
            ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BXwRead Q e o A B p i a F G)) ∧
      ∀ j i G, rc_count Q e o j → IntrinsicSum Q j e i →
        BORepeat Q e o (BUCoeff Q e o A B h) i G →
        (BUIndependent Q e o A B i ↔ ∃ C x, BUChain Q e o A B j C ∧
          BULive Q e o A B x ∧ BXwOne Q e o A B h d i G C x)

theorem bxw_core (w : rw_marked Q e o f M D P) : BXwCore Q e o := by
  intro A B h hA hB mask nh
  obtain ⟨_,⟨d,two,prime,_⟩,_⟩ := (bu_mask w hA hB).2 h mask
  exact ⟨d,two,prime,fun _ _ old pt _ _ => bxw_free w hA hB mask nh two prime old pt,
    fun _ _ chain nj _ => bxw_base w hA hB mask nh two prime chain nj,
    fun _ _ _ => bxw_rank w hA hB mask nh two prime⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bxw_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      (BXwCore Q e o) ∧
      hs_member K L (BXwCore Q e o) ∧
      ∃ f M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bxw_core w
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,_,w,kc,lc⟩

#print axioms BXwCore
#print axioms bxw_core
#print axioms bxw_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
