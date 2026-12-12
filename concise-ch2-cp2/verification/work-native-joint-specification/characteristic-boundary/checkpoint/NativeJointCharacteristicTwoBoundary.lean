import NativeJointOperatorReflectionQuotient

/-! A countermodel to a specific proposed implication from extracted operator
premises. The exact point-group, quarter-turn, reflection and nonzero-point
requirements hold in characteristic two, yet doubling is zero and no halving
map exists. This is a model of that premise subset only, not of the full
CH²/CP² datum and not a universal statement about the native checker. No native
inference rule is added or changed. The source imports only the Init-based
operator construction; it does not import complex arithmetic or Mathlib. -/
namespace Concise.NativeJointCharacteristicTwoBoundary
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore

/-- Addition is xor, with a distinct zero and nonzero point. -/
def pointGroup : PointGroup Bool where
  zero := false
  add := Bool.xor
  neg := id
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  neg_add := by intro a; cases a <;> rfl

def quarterTurn : QuarterTurn pointGroup where
  act := id
  additive := by intro a b; rfl
  square := by intro a; rfl

def reflection : Reflection pointGroup quarterTurn where
  act := id
  additive := by intro a b; rfl
  involutive := by intro a; rfl
  anti_commute := by intro a; rfl

theorem nonzero_point : true ≠ pointGroup.zero := by decide

theorem doubling_is_zero (x : Bool) : pointGroup.add x x = pointGroup.zero := by
  cases x <;> rfl

def twoWord : ScalarWord := .add .one .one

theorem generated_two_is_zero : ScalarWord.Equivalent pointGroup quarterTurn twoWord .zero :=
  doubling_is_zero

theorem generated_ring_nontrivial :
    ¬ ScalarWord.Equivalent pointGroup quarterTurn .zero .one :=
  ScalarWord.zero_ne_one pointGroup quarterTurn true nonzero_point

theorem quotient_two_is_zero :
    NativeJointOperatorScalarsQuotient.ofWord pointGroup quarterTurn twoWord =
      NativeJointOperatorScalarsQuotient.zero pointGroup quarterTurn :=
  Quotient.sound generated_two_is_zero

theorem quotient_ring_nontrivial :
    NativeJointOperatorScalarsQuotient.zero pointGroup quarterTurn ≠
      NativeJointOperatorScalarsQuotient.one pointGroup quarterTurn :=
  NativeJointOperatorScalarsQuotient.zero_ne_one pointGroup quarterTurn true nonzero_point

/-- Even an arbitrary point map cannot right-invert doubling. -/
theorem no_halving_map : ¬ ∃ h : Bool → Bool, ∀ x, pointGroup.add (h x) (h x) = x := by
  intro ⟨h, hh⟩
  have he : pointGroup.zero = true := (doubling_is_zero (h true)).symm.trans (hh true)
  exact nonzero_point he.symm

/-- All four extracted premises coexist with the failure of halving. -/
theorem extracted_premises_do_not_force_halving :
    (∃ J : QuarterTurn pointGroup, ∃ _ : Reflection pointGroup J, True) ∧
    (∃ x, x ≠ pointGroup.zero) ∧
    ScalarWord.Equivalent pointGroup quarterTurn twoWord .zero ∧
    ¬ ∃ h : Bool → Bool, ∀ x, pointGroup.add (h x) (h x) = x :=
  ⟨⟨quarterTurn, reflection, True.intro⟩, ⟨true, nonzero_point⟩,
    generated_two_is_zero, no_halving_map⟩

end Concise.NativeJointCharacteristicTwoBoundary
