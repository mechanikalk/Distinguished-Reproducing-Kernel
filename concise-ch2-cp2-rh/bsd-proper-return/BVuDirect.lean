import BVuGrowth
import BVuJump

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

/-- A single reading of multiplicities works for every following
    full pass. The prime formula precedes any growth observation. -/
def BVuRows (Q : X → X → Prop) (e o q i : X) (F G W : X → X → Prop) : Prop :=
  BInStack Q e o (BAOnes Q e) i W ∧
  ∀ j H, BORepeat Q e o G j H →
    (∀ m x, rc_count Q e o m → ¬ SameRow Q m o → BSzStop Q e o W m →
      W m x → BInLast Q e o H m x) ∧
    ∀ r, rpow_at Q e o q i r →
      (∀ p, CountPrime Q e o p → ¬ SameRow Q q p → BVuJump Q e o i j r F H p) ∧
      ∀ l k, IntrinsicSum Q i j l → BOFades Q e o F k →
        (Within Q e o l k → BVuRuns Q e o H) ∧
        (Smaller Q e o l k → BVuExcess Q e o i r H)

def BVuCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ q, IntrinsicSum Q e e q → CountPrime Q e o q →
    ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BInStack Q e o (BUCoeff Q e o A B h) i G →
      ∃ W, BVuRows Q e o q i (BUCoeff Q e o A B h) G W

theorem bvu_core (w : rw_marked Q e o f M D P) : BVuCore Q e o := by
  intro q two prime A B h hA hB mask nh i G path
  have src := (bu_reading w hA hB mask).1
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  obtain ⟨W,states,last⟩ := bsz_last w src one path
  have data := (bin_layer w src path).2
  refine ⟨W,states,?_⟩
  intro j H walk
  refine ⟨fun m x hm nm stop mx => bvu_last w data hm nm (last m x hm nm stop mx) walk,?_⟩
  intro r pow
  exact ⟨fun _ => bvu_jump w two prime hA hB mask path pow walk,
    fun _ _ => bvu_growth w two prime hA hB mask nh path pow walk⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bvu_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      (BVuCore Q e o) ∧
      hs_member K L (BVuCore Q e o) ∧
      ∃ f M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bvu_core w
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,_,w,kc,lc⟩

#print axioms BVuRows
#print axioms BVuCore
#print axioms bvu_core
#print axioms bvu_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
