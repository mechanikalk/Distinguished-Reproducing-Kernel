import BDsLayer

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

def BDsResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BCuResult Q e o K L ∧
  (∀ k r, rc_count Q e o k → rc_count Q e o r →
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BACovers Q e o r t ∧
      ∀ n u v, rc_count Q e o n → Within Q e o t n →
        BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o n u →
        am_mul Q e o k u v → Within Q e o v n) ∧
  (∀ G, BOData Q e o G → BOThin Q e o (BODiv Q e o G) →
    (∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      BOThin Q e o (BDsPass Q e o G (BSpRough Q e o t (BAOnes Q e)))) ∧
    BDsFar Q e o G ∧ (BDsSide Q e o G → BOThin Q e o G)) ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
      ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j → BDsLayer Q e o A B h i j

theorem bds_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BDsResult Q e o K L := by
  refine ⟨bcu_result w kc lc,fun _ _ => bds_sparse w,?_,
    fun _ _ hA hB _ mask _ _ _ => bds_layer w hA hB mask⟩
  intro G data thin
  have swing := bds_swing w data thin
  exact ⟨fun _ => bds_filter w data thin,bds_far w data swing,bds_down w data swing⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bds_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BDsResult Q e o K L ∧ hs_member K L (BDsResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bds_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BDsResult
#print axioms bds_result
#print axioms bds_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
