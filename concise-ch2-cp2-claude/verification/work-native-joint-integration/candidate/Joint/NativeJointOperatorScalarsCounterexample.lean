import NativeJointOperatorScalarsCore

/-! The minimum point/J hypotheses do not imply a field: doubling on the
integer point lattice has no right inverse, even among all point functions.
Integers here provide an explicit countermodel, not the claimed origin of scalars. -/
namespace Concise.NativeJointOperatorScalarsCounterexample
open NativeJointOperatorScalarsCore

def lattice : PointGroup (Int × Int) where
  zero := (0, 0)
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  neg := fun x => (-x.1, -x.2)
  add_assoc := fun _ _ _ => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  zero_add := fun _ => Prod.ext (Int.zero_add _) (Int.zero_add _)
  neg_add := fun _ => Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)

def latticeQuarterTurn : QuarterTurn lattice where
  act := fun x => (-x.2, x.1)
  additive := fun _ _ => Prod.ext Int.neg_add rfl
  square := fun _ => rfl

theorem lattice_nontrivial : (1, 0) ≠ lattice.zero := by decide

theorem doubling_has_no_right_inverse (f : (Int × Int) → (Int × Int)) :
    ¬ (∀ x, lattice.add (f x) (f x) = x) := by
  intro h
  have he := congrArg Prod.fst (h (1, 0))
  change (f (1, 0)).1 + (f (1, 0)).1 = 1 at he
  omega

def two : ScalarWord := .add .one .one

theorem two_has_no_generated_inverse :
    ¬ ∃ a : ScalarWord, ScalarWord.Equivalent lattice latticeQuarterTurn (.mul two a) .one := by
  rintro ⟨a, ha⟩
  exact doubling_has_no_right_inverse (ScalarWord.act lattice latticeQuarterTurn a) ha

theorem imaginary_unit_exists :
    ∃ a : ScalarWord, ScalarWord.Equivalent lattice latticeQuarterTurn (.mul a a) (.neg .one) :=
  ScalarWord.exists_square_neg_one lattice latticeQuarterTurn

end Concise.NativeJointOperatorScalarsCounterexample
