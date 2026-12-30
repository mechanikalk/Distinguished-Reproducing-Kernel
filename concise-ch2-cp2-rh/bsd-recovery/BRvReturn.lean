import BRvBridge
import BRvSlices
import BRvProper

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

/-- The comparison still retains the initial test and descent. The
    sign comparisons apply to the actual slices of this same row. -/
def BRvResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BMoResult Q e o K L ∧
  (∀ F G, BOData Q e o F → BOData Q e o G → BCnZero Q e o F → BCnZero Q e o G →
    (∀ n a b, rc_count Q e o n → ¬ SameRow Q n o →
      BOTotal Q e o F n a → BOTotal Q e o G n b → Within Q e o a b) →
    BOAgree Q e o F G) ∧
  (∀ G, BOData Q e o G →
    (BCnAverage Q e o G ↔ BOThin Q e o G ∧ BCnZero Q e o G) ∧
    (BCnZero Q e o G → (BOThin Q e o (BODiv Q e o G) ↔ BRvStable Q e o G)) ∧
    (BRvSaving Q e o G → BRvUniform Q e o G) ∧
    (BRvUniform Q e o G → BOThin Q e o G ∧ BRvStable Q e o G)) ∧
  (∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      BRvRead Q e o i (BUCoeff Q e o A B h) G ∧
      ∀ d a, rc_count Q e o d → ¬ SameRow Q d o → G d a → ¬ SameRow Q a o →
        ∀ t, rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o d t →
          BRvRead Q e o i (BUCoeff Q e o A B h) (BSlSlice Q e o d t G) ∧
          (¬ SameRow Q d e → ∀ l, IntrinsicSum Q i e l →
            BOFades Q e o (BUCoeff Q e o A B h) i → BOFades Q e o (BUCoeff Q e o A B h) l →
              BRvCross Q e o (BSlSlice Q e o d t G) (BSlSlice Q e o e t G))) ∧
  (∀ p, IntrinsicSum Q e e p → CountPrime Q e o p →
    ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G r j, BInStack Q e o (BUCoeff Q e o A B h) i G →
      rpow_at Q e o p i r → IntrinsicSum Q i e j →
      (∀ l, rc_count Q e o l → Within Q e o l j → BOFades Q e o (BUCoeff Q e o A B h) l) →
        ∃ n v, rc_count Q e o n ∧ Smaller Q e o r n ∧ BOTotal Q e o G n v ∧
          Smaller Q e o v o ∧ ∀ W, BInStack Q e o (BAOnes Q e) i W →
            ∃ x y, BOTotal Q e o (BSzKeep Q e o W W) n x ∧
              BOTotal Q e o (BSzRest Q e o W G) n y ∧ IntrinsicSum Q x y v) ∧
  ∀ n, IntrinsicSum Q e e n → CountPrime Q e o n →
    ∀ s d t, rpow_at Q e o n s d → am_mul Q e o n d t →
      (BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
        ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BRvTest Q e o n t A B h) ∧
      ∀ A B, Whole Q e o A → Whole Q e o B →
        ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
        ∀ i H l, BORepeat Q e o (BUCoeff Q e o A B h) i H → IntrinsicSum Q i e l →
          ¬ SameRow Q i o →
          BRvRead Q e o l (BUCoeff Q e o A B h) (BMoGap Q e o n d t (BODiv Q e o H)) ∧
          ∀ j, IntrinsicSum Q l e j → BOFades Q e o (BUCoeff Q e o A B h) l →
            BOFades Q e o (BUCoeff Q e o A B h) j →
            BRvCross Q e o (BMoGap Q e o n d t (BODiv Q e o H))
              (BSlSlice Q e o e t (BODiv Q e o H))

theorem brv_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BRvResult Q e o K L := by
  refine ⟨bmo_result w kc lc,fun _ _ => brv_ordered w,?_,?_,?_,?_⟩
  · intro G data
    exact ⟨brv_mean w data,brv_stable w data,fun bound =>
      brv_uniform w data ((brv_magnify w).mp bound),fun uniform =>
        ⟨brv_uniform_thin w data uniform,brv_stable_of_uniform w uniform⟩⟩
  · intro A B hA hB h mask _ i G path
    exact ⟨brv_layer w (bu_reading w hA hB mask).1 path,
      fun _ _ hd nd da na _ => brv_slices w hA hB mask path hd nd da na⟩
  · intro p two prime A B hA hB h mask _ i G r j
    exact brv_proper w two prime (bu_reading w hA hB mask).1 (bu_start am_refl am_refl)
  intro n two prime s d t pow nt
  exact ⟨brv_bridge w two prime pow nt,fun _ _ hA hB _ mask _ _ _ _ =>
    brv_difference w two prime hA hB mask pow nt⟩

/-- The locked input. Record the result only after constructing it. -/
theorem brv_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BRvResult Q e o K L ∧ hs_member K L (BRvResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := brv_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BRvResult
#print axioms brv_result
#print axioms brv_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
