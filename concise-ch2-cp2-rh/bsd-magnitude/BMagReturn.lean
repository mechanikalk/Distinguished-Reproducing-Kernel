import BMagTogether
import BMagObstruction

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

/-- The first absolute scan is small at the square scale in every
    layer. On the original row the absolute double total fails that
    test. Signed success there requires both signs together. -/
def BMagResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BLfResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      BWnShift Q e o (BSmSize Q e o G) ∧ BCrSmall Q e o (BSmSize Q e o G)) ∧
    (¬ BSzFlat Q e o (BSmSize Q e o (BUCoeff Q e o A B h))) ∧
    (¬ BOThin Q e o (BSmSize Q e o (BUCoeff Q e o A B h))) ∧
    (BOThin Q e o (BUCoeff Q e o A B h) →
      ((¬ BSzFlat Q e o (fun n x => BNpPart Q e o (BUCoeff Q e o A B h) n n x)) ∧
       (¬ BSzFlat Q e o (fun n x => BNpPart Q e o (BNpFlip Q o (BUCoeff Q e o A B h)) n n x))) ∧
      ¬ (∀ k, rc_count Q e o k → ¬ SameRow Q k o →
        ∃ c, rc_count Q e o c ∧
          ∀ n u v x y r, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o c n →
            BOTotal Q e o (fun i z => BNpPart Q e o (BUCoeff Q e o A B h) i i z) n u →
            BOTotal Q e o (fun i z => BNpPart Q e o (BNpFlip Q o (BUCoeff Q e o A B h)) i i z) n v →
            am_mul Q e o k u x → am_mul Q e o k v y → am_mul Q e o n n r →
            Box Q e o x r ∨ Box Q e o y r))

theorem bmag_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BMagResult Q e o K L := by
  refine ⟨blf_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh
  have data := (bu_reading w hA hB mask).1
  have large := bmag_large w hA hB mask nh
  refine ⟨fun _ _ path => ⟨bmag_shift w hA hB mask nh path,bmag_small w hA hB mask nh path⟩,
    large,fun thin => large (bmag_flat w (bmag_size_data w data)
      (fun _ _ _ _ hit => hit.1) thin),?_⟩
  intro thin
  exact ⟨bmag_signs w data large thin,bmag_together w data large thin⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bmag_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BMagResult Q e o K L ∧ hs_member K L (BMagResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bmag_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BMagResult
#print axioms bmag_result
#print axioms bmag_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
