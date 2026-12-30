import BGrRecover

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The empty chain covers the original row. Any one free enlargement
    suffices to recover the tests of all the later rows from each base. -/
def BGrResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BSlResult Q e o K L ∧ ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
      (∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
        BUCoeff Q e o A B h n x → Box Q e o x n) ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        (BOFades Q e o (BUCoeff Q e o A B h) i → ∀ p, BGrMesh Q e o p G) ∧
        (∀ l, BUAdvance Q e o A B l →
          ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ ∀ n x, rc_count Q e o n →
            ¬ SameRow Q n o → BSpAvoid Q e o t n → G n x → Box Q e o x n) ∧
        ((BUIndependent Q e o A B i ∨ ∃ l, BUAdvance Q e o A B l) →
          (∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BGrLinear Q e o k G) ∧
          ∀ p, rc_count Q e o p → ¬ SameRow Q p o → ¬ SameRow Q p e →
            (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BGrMesh Q e o p G))

theorem bgr_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BGrResult Q e o K L := by
  refine ⟨bsl_result w kc lc,?_⟩
  intro A B hA hB h mask nh
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w (bu_law w hA hB hh)
  refine ⟨fun _ _ => bgr_initial w hA hB hh,?_⟩
  intro i G path
  have same := bo_replace w src src
    (fun n _ _ hn nn => src.2.2 n n _ _ hn nn am_refl) path am_refl
  refine ⟨fun fade _ => bgr_restrict (same.mp fade),
    fun _ more => (bgr_marked w hA hB mask nh more path).2,?_⟩
  intro choice
  have cost : ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BGrLinear Q e o k G := by
    rcases choice with free|⟨_,more⟩
    · exact bgr_linear w hA hB mask nh path free
    exact (bgr_marked w hA hB mask nh more path).1
  refine ⟨cost,?_⟩
  obtain ⟨k,hk,nk,linear⟩ := cost
  intro p hp np ne
  exact ⟨fun fade => bgr_restrict (same.mp fade),fun mesh =>
    same.mpr (bgr_recover w (bo_layer w src path).2 hk nk linear hp np ne mesh)⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bgr_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BGrResult Q e o K L ∧ hs_member K L (BGrResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bgr_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BGrResult
#print axioms bgr_result
#print axioms bgr_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
