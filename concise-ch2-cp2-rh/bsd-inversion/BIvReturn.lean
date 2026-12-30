import BIvJoint
import BIvClear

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

/-- Exact agreement of the two readings across presentations of the
    same equation, and a bound on all earlier signed double totals.
    Their equivalence as rank tests remains open. -/
def BIvResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BCrResult Q e o K L ∧
  (∀ n, rc_count Q e o n →
    (∃ l h, BIvHarmonic Q e o n l h) ∧
    ∀ l h k g x y, BIvHarmonic Q e o n l h → BIvHarmonic Q e o n k g →
      am_mul Q e o h k x → am_mul Q e o g l y → SameRow Q x y) ∧
  (∀ F, BOData Q e o F → ∀ n k, rc_count Q e o n → ¬ SameRow Q n o → rc_count Q e o k →
    ∀ R : X → X → Prop,
      (∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n → R i y →
        rc_count Q e o y ∧ ∀ v x, BKAt Q e o (BODiv Q e o F) n i v →
          am_mul Q e o k v x → Box Q e o x y) →
      ∀ s v x, BOScan Q e o R o n s → BOTotal Q e o F n v →
        am_mul Q e o k v x → Box Q e o x s) ∧
  (∀ F, BOData Q e o F → ∀ j, rc_count Q e o j → ¬ SameRow Q j o →
    BOFades Q e o F j → BIvAll Q e o F j ∧ BIvRate Q e o F j) ∧
  ∃ f, ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BIvJoint Q e o f K L A B h

theorem biv_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BIvResult Q e o K L := by
  refine ⟨bcr_result w kc lc,?_,?_,?_,f,fun _ _ hA hB _ => biv_joint w kc lc hA hB⟩
  · exact fun _ hn => ⟨biv_supply w hn,fun _ _ _ _ _ _ => biv_clear w hn⟩
  · exact fun _ data _ _ hn nn hk _ prices _ _ _ => biv_inverse w data hn nn hk prices
  intro F data j hj nj fade
  have all := biv_earlier w data hj nj fade
  exact ⟨all,biv_original w data all⟩

/-- The locked input. Record the result only after constructing it. -/
theorem biv_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BIvResult Q e o K L ∧ hs_member K L (BIvResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := biv_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BIvResult
#print axioms biv_result
#print axioms biv_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
