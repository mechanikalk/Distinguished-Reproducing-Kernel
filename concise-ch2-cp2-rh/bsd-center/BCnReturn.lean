import BCnSample
import BCnMark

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

/-- On arbitrary signed rows the next pass relates the two readings.
    Specialize to the unchanged cubic row and its actual rational picks. -/
def BCnResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BGrResult Q e o K L ∧
  (∀ G, BOData Q e o G →
    (BCnAverage Q e o G → BOThin Q e o G) ∧
    (BOThin Q e o (BODiv Q e o G) →
      (BOThin Q e o G ↔ BCnAverage Q e o G) ∧ (BOThin Q e o G → BCnZero Q e o G))) ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        (∀ j, IntrinsicSum Q i e j → BOFades Q e o (BUCoeff Q e o A B h) j →
          BCnLayer Q e o (BUCoeff Q e o A B h) G i) ∧
        ((BUIndependent Q e o A B i ∨ ∃ l, BUAdvance Q e o A B l) →
          BCnSample Q e o (BUCoeff Q e o A B h) G i) ∧
        (¬ SameRow Q i o →
          (BUIndependent Q e o A B i → ∃ C H, BVPick Q e o A B i C H ∧
            BVOutside Q e o (BCnMark Q e o A B h i H G)) ∧
          ∀ j H, BUAdvance Q e o A B j → BVList Q e o A B i H →
            BVOutside Q e o (BCnMark Q e o A B h i H G))

theorem bcn_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BCnResult Q e o K L := by
  refine ⟨bgr_result w kc lc,?_,?_⟩
  · exact fun _ data => ⟨bcn_backward w data,fun next =>
      ⟨bcn_descent w data next,fun thin => bcn_adjacent w data thin next⟩⟩
  intro A B hA hB h mask nh i G path
  exact ⟨fun _ => bcn_layer w hA hB mask path,bcn_sample w hA hB mask nh path,
    fun ni => ⟨bcn_pick w hA hB mask nh path ni,
      fun _ _ => bcn_marks w hA hB mask nh path ni⟩⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bcn_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BCnResult Q e o K L ∧ hs_member K L (BCnResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bcn_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BCnResult
#print axioms bcn_result
#print axioms bcn_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
