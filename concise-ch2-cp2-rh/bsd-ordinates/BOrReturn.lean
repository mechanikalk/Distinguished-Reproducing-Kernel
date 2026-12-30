import BOrBare
import BOrCriterion
import BOrDirection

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

/-- Compare the two readings on the same equation. At any depth
    the empty list suffices for the weighted test. At a successor
    we may instead keep the entire preceding list fixed. -/
def BOrResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BRmResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔
        ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
          ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
            Within Q e o b c → ∃ p a n v x g z,
              BOrLoss Q e o A B h (fun _ _ => False) (BUCoeff Q e o A B h) c p a n ∧ BKAt Q e o G n p v ∧
              am_mul Q e o p v x ∧ am_mul Q e o k x g ∧ am_mul Q e o n n z ∧ Box Q e o g z) ∧
      ∀ j, IntrinsicSum Q i e j →
        (BUIndependent Q e o A B j ↔
          ∃ C F x y z, BVPick Q e o A B i C F ∧ BUFree Q e o A B C x ∧
            BUPoint Q e o A B x y ∧ ¬ Whole Q e o y ∧ IntrinsicSum Q y z o ∧
            ∀ d, rc_count Q e o d → BVOutside Q e o (fun p =>
            ∃ b r a l m t u, Within Q e o d b ∧ Within Q e o d r ∧ IntrinsicSum Q b r p ∧
              IntrinsicSum Q l e t ∧ IntrinsicSum Q m e u ∧
              BVCell Q e o p x y t ∧ BVCell Q e o p x z u ∧ ¬ SameRow Q t u ∧
              BOrLoss Q e o A B h F G b p a l ∧ BOrLoss Q e o A B h F G r p a m)) ∧
        ∀ F, BVList Q e o A B i F →
          (∃ b, rc_count Q e o b ∧ ∀ c d, rc_count Q e o c → ¬ SameRow Q c o →
              Within Q e o b c → rc_count Q e o d →
              ∃ p a n, ¬ Within Q e o p d ∧ BOrLoss Q e o A B h F G c p a n) ∧
          (∀ k, rc_count Q e o k → ¬ SameRow Q k o →
            ∃ b, rc_count Q e o b ∧ ∀ c p a n v g z, Within Q e o b c →
              BOrLoss Q e o A B h F G c p a n → BKAt Q e o (BODiv Q e o G) n p v →
              am_mul Q e o k v g → am_mul Q e o n n z → Box Q e o g z) ∧
          (BOFades Q e o (BUCoeff Q e o A B h) j ↔
            ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
            ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
              Within Q e o b c → ∃ p a n v x g z,
                BOrLoss Q e o A B h F G c p a n ∧ BKAt Q e o (BODiv Q e o G) n p v ∧
                am_mul Q e o p v x ∧ am_mul Q e o k x g ∧ am_mul Q e o n n z ∧ Box Q e o g z) ∧
          (BOFades Q e o (BUCoeff Q e o A B h) j ↔
            ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
            ∃ b, rc_count Q e o b ∧ ∀ c p a n v x g z,
              rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
              rc_count Q e o p → ¬ SameRow Q p o → rc_count Q e o n →
              CountDivision Q e o p n c a → BKAt Q e o (BODiv Q e o G) n p v →
              am_mul Q e o p v x → am_mul Q e o k x g → am_mul Q e o n n z → Box Q e o g z)

theorem bor_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BOrResult Q e o K L := by
  refine ⟨brm_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh i G path
  refine ⟨(bor_criterion w hA hB mask nh (bo_begin am_refl) (bv_empty am_refl) path).1,?_⟩
  intro j ij
  refine ⟨bor_direction w hA hB mask nh path ij,?_⟩
  intro F list
  have next := bo_more path ij
  have data := (bo_layer w (bu_reading w hA hB mask).1 next).2
  exact ⟨bor_access w hA hB mask nh path list,
    bor_bare w data (bcv_first w hA hB mask nh next),
    bor_criterion w hA hB mask nh path list next⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bor_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BOrResult Q e o K L ∧ hs_member K L (BOrResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bor_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BOrResult
#print axioms bor_result
#print axioms bor_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
