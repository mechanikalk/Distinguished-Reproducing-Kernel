import OPClassTest

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Along a divisor chain, equal classes are only possible for
    equal rows or for the two ends of the entire chain. Multiply
    by the complement of the later divisor to test the unit class. -/
theorem op_class_chain (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (nb : ¬ SameRow Q b o) (be : CongruentCount Q e o d b e)
    (whole : ∀ a, rc_count Q e o a → (¬ SameRow Q a e) → CountDvd Q e o a b →
      CongruentCount Q e o d a e → SameRow Q a b)
    (hp : rc_count Q e o p) (pq : CountDvd Q e o p q) (qb : CountDvd Q e o q b)
    (same : CongruentCount Q e o d p q) :
    SameRow Q p q ∨ (SameRow Q p e ∧ SameRow Q q b) := by
  obtain ⟨j,hj,pj⟩ := pq
  obtain ⟨i,hi,qi⟩ := qb
  have ni : ¬ SameRow Q i o := fun io => nb ((am_zero w qi).mpr (.inr io))
  obtain ⟨a,ha,pi⟩ := cd_mul w hp hi
  rcases hs_row_cases w a e with ae|ne
  · have one := factor_one w hp hi (am_move w pi am_refl am_refl ae)
    have qe := am_one_right w (cd_axis w (count_mul w hp hj pj))
    exact .inr ⟨one.1,am_congr w qe qi am_refl (am_rev one.2)⟩
  have cls := residue_trans w hd (residue_mul_right w hd nd same hi pi qi) be
  obtain ⟨v,_,ji⟩ := cd_mul w hj hi
  have aj := am_compose w pi (aq_comm w ji (cd_axis w hi)) (op_reassociate w pj ji qi)
  have ab := whole a ha ne ⟨j,hj,aj⟩ cls
  exact .inl ((am_cancel w ni (aq_comm w pi (cd_axis w hi))
    (aq_comm w qi (cd_axis w hi))).mpr ab)

#print axioms op_class_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
