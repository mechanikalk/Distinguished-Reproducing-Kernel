import BDvOrder
import BDvPrime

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

/-- Only the original coefficient, its actual layers and their sums.
    The comparison at two and the prime accounting are unconditional.
    The growth conclusions use one fade at the displayed depth k. -/
def BDvCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H →
      (Smaller Q e o i j → ∃ p x y, IntrinsicSum Q e e p ∧ BOTotal Q e o G p x ∧
        BOTotal Q e o H p y ∧ Smaller Q e o x y) ∧
      ∀ k, BOFades Q e o (BUCoeff Q e o A B h) k →
        (Within Q e o i j → Within Q e o j k → BDvRuns Q e o G H) ∧
        (Smaller Q e o j k →
          (SameRow Q i j ↔ ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o →
            BOTotal Q e o G n x → BOTotal Q e o H n y → Within Q e o x y) ∧
          (Smaller Q e o i j → ∃ n x y, rc_count Q e o n ∧ ¬ SameRow Q n o ∧
            BOTotal Q e o G n x ∧ BOTotal Q e o H n y ∧ Smaller Q e o y x))) ∧
    ∀ j H, BORepeat Q e o G j H →
      (∀ n x y d, rc_count Q e o n → BOTotal Q e o (BODiv Q e o G) n x →
        BOTotal Q e o (BODiv Q e o H) n y → IntrinsicSum Q x d y → BDvPrime Q e o G H j n d) ∧
      ∀ a c k, ¬ SameRow Q j o → IntrinsicSum Q i j a → IntrinsicSum Q a e c →
        Smaller Q e o c k → BOFades Q e o (BUCoeff Q e o A B h) k →
        ∃ n x y d, rc_count Q e o n ∧ ¬ SameRow Q n o ∧
          BOTotal Q e o (BODiv Q e o G) n x ∧ BOTotal Q e o (BODiv Q e o H) n y ∧
          IntrinsicSum Q x d y ∧ Smaller Q e o d o ∧ BDvPrime Q e o G H j n d

theorem bdv_core (w : rw_marked Q e o f M D P) : BDvCore Q e o := by
  intro A B h hA hB mask nh i G path
  have src := (bu_reading w hA hB mask).1
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  constructor
  · intro j H other
    refine ⟨bdv_two w hA hB mask path other,?_⟩
    intro k fade
    exact ⟨fun ij jk => bdv_runs w hA hB mask nh path other ij jk fade,
      fun jk => ⟨bdv_order w hA hB mask path other jk fade,
        fun ij => bdv_reverse w src one path other ij jk fade⟩⟩
  intro j H walk
  exact ⟨fun _ _ _ _ => bdv_prime w (bo_layer w src path).2 (bk_unit w one path) walk,
    fun _ _ _ => bdv_excess w src one path walk⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bdv_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      (BDvCore Q e o) ∧
      hs_member K L (BDvCore Q e o) ∧
      ∃ f M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bdv_core w
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,_,w,kc,lc⟩

#print axioms BDvCore
#print axioms bdv_core
#print axioms bdv_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
