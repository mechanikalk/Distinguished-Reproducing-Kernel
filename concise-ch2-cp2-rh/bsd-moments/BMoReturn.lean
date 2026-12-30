import BMoBridge
import BMoSame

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

/-- Read the actual coefficient, all its active slices, and the
    aligned differences at the same thresholds used for line closure. -/
def BMoResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BSzResult Q e o K L ∧
  (∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      BMoLaw Q e o G ∧
      ∀ d a, rc_count Q e o d → ¬ SameRow Q d o → G d a → ¬ SameRow Q a o →
        ∀ t, rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o d t →
          BMoLaw Q e o (BSlSlice Q e o d t G) ∧
          ∀ l, IntrinsicSum Q i e l → BOFades Q e o (BUCoeff Q e o A B h) l →
            BMoFar Q e o (BSlSlice Q e o d t G) ∧
            (BMoSide Q e o (BSlSlice Q e o d t G) → BOFades Q e o (BUCoeff Q e o A B h) i)) ∧
  ∀ n, IntrinsicSum Q e e n → CountPrime Q e o n →
    ∀ s d t, rpow_at Q e o n s d → am_mul Q e o n d t →
      (BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
        ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BMoTest Q e o n d t A B h) ∧
      ∀ A B, Whole Q e o A → Whole Q e o B →
        ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
        (∀ i l, rc_count Q e o i → IntrinsicSum Q i e l →
          (BUIndependent Q e o A B l ↔ ∃ C x, BUChain Q e o A B i C ∧ BULive Q e o A B x ∧
            BMoMeet Q e o A B n t C (BUSpan Q e o A B C x))) ∧
        (∀ i H l, BORepeat Q e o (BUCoeff Q e o A B h) i H → IntrinsicSum Q i e l →
          BMoRead Q e o n d t i l (BUCoeff Q e o A B h) H (BODiv Q e o H)) ∧
        (∀ r q, rc_count Q e o r → ¬ SameRow Q r o → am_mul Q e o r r q → am_mul Q e o n q d →
          ∀ i H l, BORepeat Q e o (BUCoeff Q e o A B h) i H → IntrinsicSum Q i e l →
            ¬ SameRow Q i o →
            (∀ C x, BMoPart Q e o A B n d C x ↔ BMoPart Q e o A B n t C x) ∧
            ∃ y, BMoGap Q e o n d t (BODiv Q e o H) t y ∧ rc_count Q e o y ∧ ¬ SameRow Q y o) ∧
        ∀ H I u, BPEven Q e o n d → BUClosed Q e o A B H → BUClosed Q e o A B I →
          H u → I u → BPoFamily Q e o A B n d u → ¬ BPoFamily Q e o A B n t u →
          ((∀ x, BMoPart Q e o A B n d H x → BMoPart Q e o A B n d I x) ↔
           (∀ x, BMoPart Q e o A B n t H x → BMoPart Q e o A B n t I x)) ∧
          (BUProper (BMoPart Q e o A B n d H) (BMoPart Q e o A B n d I) ↔
           BUProper (BMoPart Q e o A B n t H) (BMoPart Q e o A B n t I))

theorem bmo_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BMoResult Q e o K L := by
  refine ⟨bsz_result w kc lc,?_,?_⟩
  · intro A B hA hB h mask _ i G path
    refine ⟨bmo_law w (bo_layer w (bu_reading w hA hB mask).1 path).2,?_⟩
    intro d a hd nd da na t
    exact bmo_slice w (bsl_active w hA hB mask path hd nd da na)
  intro n two prime s d t pow nt
  refine ⟨bmo_bridge w two prime pow nt,?_⟩
  intro A B hA hB h mask nh
  have reach := bmo_reach w two prime hA hB mask nh pow nt
  have hd := (tally_input w ((multiplicity_power w prime pow n).1 am_refl)).1
  exact ⟨fun _ _ => bmo_rank w reach,fun _ _ _ => bmo_read w two prime hA hB mask pow nt,
    fun _ _ hr nr rr nq _ _ _ path il => bmo_distinguish w prime hA hB hr nr rr nq nt
      (bmo_read w two prime hA hB mask pow nt path il),
    fun _ _ _ even => bmo_reflect w two prime hA hB (.inl hd) even nt⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bmo_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BMoResult Q e o K L ∧ hs_member K L (BMoResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bmo_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BMoResult
#print axioms bmo_result
#print axioms bmo_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
