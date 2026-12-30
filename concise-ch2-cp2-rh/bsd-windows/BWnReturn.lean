import BWnShift
import BWnThin
import BWnTransfer
import BWnSquare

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

/-- Inspect any two layers of the original coefficient. The tests on
    first sums and on local changes agree across depths. The test on the
    levels of the double totals remains specific to the chosen depth.
    The final equivalence retains both directions of the open question. -/
def BWnResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BCvResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
  ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
  (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    BWnShift Q e o G ∧ BWnChord Q e o G ∧
    (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BWnSquare Q e o G) ∧
    (BWnSlope Q e o G ↔ BWnFlat Q e o G) ∧
    ∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H →
    (BWnSlope Q e o G ↔ BWnSlope Q e o H) ∧
    (BWnFlat Q e o G ↔ BWnFlat Q e o H) ∧
    (BOFades Q e o (BUCoeff Q e o A B h) j →
      BWnSlope Q e o G ∧ BWnFlat Q e o G ∧ (Within Q e o i j →
        ∀ m C c, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o C → ¬ SameRow Q C o →
          rc_count Q e o c → ∃ n r l, rc_count Q e o n ∧ Smaller Q e o c n ∧
            BWnRoot Q e o n r ∧ am_mul Q e o C r l ∧ ∀ j t x y z, rc_count Q e o j →
              Within Q e o j l → IntrinsicSum Q n j t → BOTotal Q e o G t x →
              am_mul Q e o m x y → am_mul Q e o t t z → Box Q e o y z))) ∧
  (BUClaim Q e o A B h ↔ ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (BUIndependent Q e o A B i ↔ BWnSquare Q e o G))

theorem bwn_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BWnResult Q e o K L := by
  refine ⟨bcv_result w kc lc,?_⟩
  intro A B hA hB h mask nh
  have src := (bu_reading w hA hB mask).1
  have tests : ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      BWnShift Q e o G ∧ BWnChord Q e o G ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BWnSquare Q e o G) ∧
      (BWnSlope Q e o G ↔ BWnFlat Q e o G) := by
    intro i G path
    have data := (bo_layer w src path).2
    have shift := bwn_shift w hA hB mask nh path
    have chord := bwn_chord w data shift
    exact ⟨shift,chord,bwn_square w src path chord,⟨bwn_flat w data chord,bwn_slope w data chord⟩⟩
  constructor
  · intro i G path
    obtain ⟨shift,chord,square,eq⟩ := tests i G path
    refine ⟨shift,chord,square,eq,?_⟩
    intro j H other
    have same := (bwn_same w src path).symm.trans (bwn_same w src other)
    have changes := eq.symm.trans (same.trans (tests j H other).2.2.2)
    refine ⟨same,changes,?_⟩
    intro fade
    have thin := (bo_replace w src src
      (fun n _ _ hn nn => src.2.2 n n _ _ hn nn am_refl) other am_refl).mp fade
    have flat := changes.mpr (bwn_thin w (bo_layer w src other).2 thin)
    refine ⟨eq.mpr flat,flat,?_⟩
    rintro ⟨d,hd,id⟩
    have data := (bo_layer w src path).2
    exact bwn_runs w data flat (bcv_first w hA hB mask nh path)
      (bex_descend w data ((bsp_split w src path hd id).mp fade))
  constructor
  · intro claim i G path
    exact (claim i (bo_layer w src path).1).trans (tests i G path).2.2.1
  intro joint i hi
  obtain ⟨G,path⟩ := bo_supply (F:=BUCoeff Q e o A B h) hi
  exact (joint i G path).trans (tests i G path).2.2.1.symm

/-- The locked input. Record the result only after constructing it. -/
theorem bwn_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BWnResult Q e o K L ∧ hs_member K L (BWnResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bwn_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BWnResult
#print axioms bwn_result
#print axioms bwn_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
