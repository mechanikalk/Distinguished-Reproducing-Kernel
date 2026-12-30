import BCrFixed
import BCrUp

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

/-- One successful depth bounds the first sums at every depth.
    Earlier double totals pass on arbitrarily late intervals of each
    prescribed length. Bounded starts give the exact original test.
    Whether independence supplies and follows from that bound is open. -/
def BCrResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BExResult Q e o K L ∧
  (∀ F, BOData Q e o F → ∀ i G, BORepeat Q e o F i G →
    (BCrSmall Q e o F ↔ BCrSmall Q e o G) ∧
    (∀ k, BOFades Q e o F k → BCrSmall Q e o G) ∧
    ∀ j k, rc_count Q e o j → IntrinsicSum Q i j k → BOFades Q e o F k →
      ∀ m c l, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o c → rc_count Q e o l →
        ∃ n b, rc_count Q e o n ∧ Smaller Q e o c n ∧ IntrinsicSum Q n l b ∧
          ∀ x u y z, rc_count Q e o x → Within Q e o n x → Within Q e o x b →
            BOTotal Q e o G x u → am_mul Q e o m u y → am_mul Q e o x x z → Box Q e o y z) ∧
  ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
    (BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        (BUIndependent Q e o A B i ↔ BCrFixed Q e o t G)) ∧
    ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h →
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BCrFixed Q e o t G) ∧
        ∀ j k, rc_count Q e o j → IntrinsicSum Q i j k →
          BOFades Q e o (BUCoeff Q e o A B h) k → BCrCube Q e o t G

theorem bcr_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BCrResult Q e o K L := by
  refine ⟨bex_result w kc lc,?_,?_⟩
  · intro F src i G path
    have same := bcr_same w src path
    refine ⟨same,fun _ fade => same.mp (bcr_descend w src fade),?_⟩
    intro j k hj ij fade
    have data := (bo_layer w src path).2
    have next := (bsp_split w src path hj ij).mp fade
    exact bcr_run w data (bcr_descend w data next) (bex_descend w data next)
  intro t ht nt
  refine ⟨bcr_bridge w ht nt,?_⟩
  intro A B hA hB h mask i G path
  refine ⟨bcr_test w hA hB mask path ht nt,?_⟩
  intro j k hj ij fade
  exact bcr_cube w hA hB mask path ht nt
    ((bsp_split w (bu_reading w hA hB mask).1 path hj ij).mp fade)

/-- The locked input. Record the result only after constructing it. -/
theorem bcr_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BCrResult Q e o K L ∧ hs_member K L (BCrResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bcr_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BCrResult
#print axioms bcr_result
#print axioms bcr_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
