import Init

/-! The exact two-option arithmetic leaf operation, using exhaustive unary
case splits. This avoids the sparse simultaneous-match helper. Nat, Bool,
Option, structural computation, and Lean's kernel remain the substrate. -/
namespace Concise.OptionLeafCore

def checkPair (test : Nat → Nat → Bool) (x y : Option Nat) : Bool :=
  match x with
  | none => false
  | some m =>
    match y with
    | none => false
    | some n => test m n

def checkEq (x y : Option Nat) : Bool := checkPair (fun m n => m == n) x y

def checkNe (x y : Option Nat) : Bool := checkPair (fun m n => decide (m ≠ n)) x y

theorem checkPair_none_left (test : Nat → Nat → Bool) (y : Option Nat) :
    checkPair test none y = false := rfl

theorem checkPair_none_right (test : Nat → Nat → Bool) (x : Option Nat) :
    checkPair test x none = false := by
  cases x <;> rfl

theorem checkPair_some (test : Nat → Nat → Bool) (m n : Nat) :
    checkPair test (some m) (some n) = test m n := rfl

theorem checkEq_sound (m n : Nat) (h : checkEq (some m) (some n) = true) : m = n :=
  of_decide_eq_true h

theorem checkNe_sound (m n : Nat) (h : checkNe (some m) (some n) = true) : m ≠ n :=
  of_decide_eq_true h

end Concise.OptionLeafCore
