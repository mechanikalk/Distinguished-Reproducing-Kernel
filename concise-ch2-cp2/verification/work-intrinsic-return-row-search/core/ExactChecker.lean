import Init

/- Local source excerpt from Concise/CubicCheckerCore.lean, lines 21–107.
   This is the checker before the particular coefficient problem is supplied. -/
set_option autoImplicit false
namespace Concise.CubicCheckerCore

set_option genInjectivity false in
inductive Term where
  | lit (n : Nat)
  | plus (a b : Term)
  deriving DecidableEq

set_option genInjectivity false in
inductive Formula where
  | equal (a b : Term)
  | conj (a b : Formula)
  deriving DecidableEq

set_option genInjectivity false in
inductive Proof where
  | refl (a : Term)
  | closed (a b : Term)
  | conj (p q : Proof)

def evalTerm : Term → Nat
  | .lit n => n
  | .plus a b => evalTerm a + evalTerm b

def Holds : Formula → Prop
  | .equal a b => evalTerm a = evalTerm b
  | .conj a b => Holds a ∧ Holds b

def checkClosed (a b : Term) : Bool := decide (evalTerm a = evalTerm b)

/-- Infer a conclusion only after actually checking each arithmetic leaf. -/
def infer : Proof → Option Formula
  | .refl a => some (.equal a a)
  | .closed a b => if checkClosed a b then some (.equal a b) else none
  | .conj p q => do return .conj (← infer p) (← infer q)

def check (p : Proof) (φ : Formula) : Bool := decide (infer p = some φ)

theorem infer_closed_of_checked (a b : Term) (h : checkClosed a b = true) :
    infer (.closed a b) = some (.equal a b) := by
  change (if checkClosed a b then some (Formula.equal a b) else none) = _
  rw [h]
  rfl

theorem infer_conj_of_infers {p q : Proof} {a b : Formula}
    (hp : infer p = some a) (hq : infer q = some b) :
    infer (.conj p q) = some (.conj a b) := by
  change (infer p >>= fun a => infer q >>= fun b => some (Formula.conj a b)) = _
  rw [hp, hq]
  rfl

theorem infer_sound (p : Proof) (φ : Formula) (h : infer p = some φ) : Holds φ := by
  induction p generalizing φ with
  | refl a => cases Option.some.inj h; rfl
  | closed a b =>
    cases hc : checkClosed a b with
    | false =>
      change (if checkClosed a b then some (.equal a b) else none) = some φ at h
      rw [hc] at h
      cases h
    | true =>
      change (if checkClosed a b then some (.equal a b) else none) = some φ at h
      rw [hc] at h
      cases Option.some.inj h
      change evalTerm a = evalTerm b
      exact of_decide_eq_true hc
  | conj p q hp hq =>
    cases hi : infer p with
    | none =>
      change (infer p >>= fun a => infer q >>= fun b => some (.conj a b)) = some φ at h
      rw [hi] at h
      cases h
    | some a =>
      cases hj : infer q with
      | none =>
        change (infer p >>= fun a => infer q >>= fun b => some (.conj a b)) = some φ at h
        rw [hi, hj] at h
        cases h
      | some b =>
        change (infer p >>= fun a => infer q >>= fun b => some (.conj a b)) = some φ at h
        rw [hi, hj] at h
        cases Option.some.inj h
        exact ⟨hp _ hi, hq _ hj⟩

theorem check_of_infer (p : Proof) (φ : Formula) (h : infer p = some φ) :
    check p φ = true := decide_eq_true h

theorem check_sound (p : Proof) (φ : Formula) (h : check p φ = true) : Holds φ :=
  infer_sound p φ (of_decide_eq_true h)

#print axioms Term
#print axioms Formula
#print axioms Proof
#print axioms evalTerm
#print axioms Holds
#print axioms checkClosed
#print axioms infer
#print axioms check
#print axioms infer_closed_of_checked
#print axioms infer_conj_of_infers
#print axioms infer_sound
#print axioms check_of_infer
#print axioms check_sound
end Concise.CubicCheckerCore
