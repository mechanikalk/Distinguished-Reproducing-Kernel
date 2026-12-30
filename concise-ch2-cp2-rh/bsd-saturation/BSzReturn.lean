import BSzMeet
import BSzLaw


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

/-- Read the two sides on the same equation. In the last clause the
    count t in the jump is the vertex count of the given cube. -/
def BSzResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BInResult Q e o K L ∧
  (BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
      ∀ s W H, BInStack Q e o (BAOnes Q e) s W → BORepeat Q e o (BUCoeff Q e o A B h) s H →
        (BUIndependent Q e o A B s ↔ BOThin Q e o (BSzRest Q e o W H))) ∧
  ∀ n, IntrinsicSum Q e e n → CountPrime Q e o n →
    ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
      (∀ i d, rpow_at Q e o n i d → ∃ t, am_mul Q e o n d t ∧
        (∀ s j, rc_count Q e o s → IntrinsicSum Q s e j →
          (BUIndependent Q e o A B j ↔ ∃ C z, BUChain Q e o A B s C ∧
            BSzMeet Q e o A B n t C z ∧ BSzDrop Q e o A B n t C z)) ∧
        ∀ l C u, am_mul Q e o n t l → BUClosed Q e o A B C → C u →
          BPoFamily Q e o A B n t u → ¬ BPoFamily Q e o A B n l u →
            BSzPivot Q e o A B n t l C u) ∧
      (∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H →
        ∀ s G, BInStack Q e o H s G → ∃ W, BSzLaw Q e o s H G W) ∧
      ∀ s G, BInStack Q e o (BUCoeff Q e o A B h) s G →
        ∃ W, BSzLaw Q e o s (BUCoeff Q e o A B h) G W ∧
          ∀ i t V, BCuList Q e o A B i V → IntrinsicSum Q i e t → rpow_at Q e o n s t →
            BVOutside Q e o (BSzGrid Q e o A B h s t V W G)

theorem bsz_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BSzResult Q e o K L := by
  refine ⟨bin_result w kc lc,bsz_bridge w,?_⟩
  intro n two prime A B hA hB h mask nh
  have src := (bu_reading w hA hB mask).1
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  refine ⟨?_,?_,?_⟩
  · intro i d pow
    obtain ⟨t,nd,_,_,reach⟩ := bin_reach w two prime hA hB mask nh pow
    exact ⟨t,nd,fun _ _ => bsz_rank w two prime hA hB reach,
      fun _ _ _ => bsz_pivot w two prime hA hB mask nh pow nd⟩
  · intro j H full s G path
    exact bsz_law w (bo_layer w src full).2 (bk_unit w one full) path
  intro s G path
  obtain ⟨W,law⟩ := bsz_law w src one path
  exact ⟨W,law,fun _ _ _ => bsz_cube w two prime hA hB mask nh path law.1⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bsz_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BSzResult Q e o K L ∧ hs_member K L (BSzResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bsz_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BSzResult
#print axioms bsz_result
#print axioms bsz_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
