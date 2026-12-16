import SignedExactTableSlice
import SignedExactTableDirection
import SignedExactDecision
import SignedExactQuiet
import SignedExactMiddle
import SignedExactNull
import SignedExactRotation
import SignedExactSquareGap
import SignedExactTruth
import SignedExactExchangeReturn
import SignedExactAdmission
import SignedExactExample
import SignedExactFour

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Recover the unit comparison on both faces and record it on
    the pair, including its rejection of every other scale. -/
theorem hs_exact_record (sol : rax_solution Q e K L) :
    ∃ o, pure_record K (pure_record L (
      ConstantRow K o e ∧ ConstantRow L o e ∧
      (∀ c, ((∀ x y z, hs_rescale Q e o c K x y z ↔ K x y z) ↔ SameRow Q e c) ∧
            ((∀ x y z, hs_rescale Q e o c L x y z ↔ L x y z) ↔ SameRow Q e c)) ∧
      ∀ c, ¬ SameRow Q e c → Aligned Q e c → ∀ y,
        (hs_rescale Q e o c K o y c ∧ ¬ K o y c) ∧
        (hs_rescale Q e o c L o y c ∧ ¬ L o y c))) := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have a : ConstantRow K o e := (hs_constant_cells w k l).1.mpr ⟨am_refl,am_refl⟩
  have b : ConstantRow L o e := (hs_constant_cells w k l).2.mpr ⟨am_refl,am_refl⟩
  refine ⟨o,(au_both (rax_solution_iff.mp sol)).mpr ⟨a,b,hs_exact_faces w k l,?_⟩⟩
  intro c diff axis y
  have act := am_one_right w axis
  exact ⟨hs_exact_mismatch a (fun t z h =>
      ac_compact_unique w ((k o t e).mp (a t)) ((k o t z).mp h)) act diff y,
    hs_exact_mismatch b (fun t z h =>
      ac_partner_unique w ((l o t e).mp (b t)) ((l o t z).mp h)) act diff y⟩

#print axioms hs_exact_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
