import BSlRed
import BSlControl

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

def BSlResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BDsResult Q e o K L ∧ BSlControl Q e o ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        G e e ∧
        (∀ t j, rc_count Q e o t → ¬ SameRow Q t o →
          (BOFades Q e o (BSpRough Q e o t G) j ↔ BOFades Q e o G j)) ∧
        (∀ d a, rc_count Q e o d → ¬ SameRow Q d o → G d a → ¬ SameRow Q a o →
          BSlActive Q e o (BUCoeff Q e o A B h) G i d a) ∧
        BVOutside Q e o (fun p => ∃ b y, BSlFork Q e o (BUCoeff Q e o A B h) G i p b y) ∧
        (∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          ∃ p b y, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧
            BSlFork Q e o (BUCoeff Q e o A B h) G i p b y) ∧
        (∀ C H, BVPick Q e o A B i C H → BSlJoint Q e o A B h i C H G) ∧
        (BUIndependent Q e o A B i →
          ∃ C H, BVPick Q e o A B i C H ∧ BSlJoint Q e o A B h i C H G) ∧
        ∀ j, ¬ SameRow Q j o → BOFades Q e o G j →
          ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
            ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧
              BSlRed Q e o (BUCoeff Q e o A B h) i p

theorem bsl_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BSlResult Q e o K L := by
  refine ⟨bds_result w kc lc,bsl_control w,?_⟩
  intro A B hA hB h mask nh i G path
  refine ⟨bk_unit w (bu_start am_refl am_refl) path,fun _ _ => bsl_layer w hA hB mask path,
    fun _ _ => bsl_active w hA hB mask path,bsl_fresh w hA hB mask nh path,
    fun _ => bsl_extend w hA hB mask nh path,
    fun _ _ => bsl_joint w hA hB mask nh path,?_,
    fun _ nj fade _ => bsl_red w hA hB mask path nj fade⟩
  rintro ⟨C,chain⟩
  obtain ⟨H,pick⟩ := bv_pick chain
  exact ⟨C,H,pick,bsl_joint w hA hB mask nh path pick⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bsl_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BSlResult Q e o K L ∧ hs_member K L (BSlResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bsl_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BSlResult
#print axioms bsl_result
#print axioms bsl_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
