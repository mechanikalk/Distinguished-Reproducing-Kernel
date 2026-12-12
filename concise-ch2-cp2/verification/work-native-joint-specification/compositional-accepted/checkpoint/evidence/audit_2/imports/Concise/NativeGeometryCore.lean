import Init

/-! Executable scalar syntax and guarded rational/star polynomial checking.
The geometric interpretation and its soundness proof are separate. No geometric
theorem name, semantic truth oracle, or arbitrary proposition is a checker input. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeGeometryCore

inductive Term where
  | var (index : Nat)
  | zero
  | one
  | neg (a : Term)
  | add (a b : Term)
  | mul (a b : Term)
  | inv (a : Term)
  | conj (a : Term)
  deriving DecidableEq, Repr

inductive Formula where
  | eq (a b : Term)
  | nonzero (a : Term)
  | conj (a b : Formula)
  | imp (a b : Formula)
  | all (index : Nat) (body : Formula)
  deriving DecidableEq, Repr

structure Atom where
  index : Nat
  starred : Bool
  deriving DecidableEq, Repr

abbrev Monomial := List Atom
abbrev Polynomial := List (Monomial × Int)
abbrev Context := List Term

def Atom.star (a : Atom) : Atom := ⟨a.index, !a.starred⟩

def atomLT (a b : Atom) : Bool :=
  decide (a.index < b.index) || (decide (a.index = b.index) && !a.starred && b.starred)

def monomialLT : Monomial → Monomial → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then monomialLT as bs else atomLT a b

def insertAtom (a : Atom) : Monomial → Monomial
  | [] => [a]
  | b :: bs => if atomLT a b then a :: b :: bs else b :: insertAtom a bs

def monomialMul : Monomial → Monomial → Monomial
  | [], b => b
  | a :: as, b => insertAtom a (monomialMul as b)

def monomialConj : Monomial → Monomial
  | [] => []
  | a :: as => insertAtom a.star (monomialConj as)

/-- Insert one coefficient, combining matching monomials and removing zero sums. -/
def insertCoeff (m : Monomial) (c : Int) : Polynomial → Polynomial
  | [] => if c = 0 then [] else [(m, c)]
  | (n, d) :: ps =>
      if c = 0 then (n, d) :: ps
      else if m = n then
        if c + d = 0 then ps else (m, c + d) :: ps
      else if monomialLT m n then (m, c) :: (n, d) :: ps
      else (n, d) :: insertCoeff m c ps

def polyZero : Polynomial := []
def polyOne : Polynomial := [([], 1)]
def polyAtom (a : Atom) : Polynomial := [([a], 1)]

def polyAdd : Polynomial → Polynomial → Polynomial
  | [], q => q
  | (m, c) :: p, q => insertCoeff m c (polyAdd p q)

def polyNeg : Polynomial → Polynomial
  | [] => []
  | (m, c) :: p => (m, -c) :: polyNeg p

def polyScale (m : Monomial) (c : Int) : Polynomial → Polynomial
  | [] => []
  | (n, d) :: p => insertCoeff (monomialMul m n) (c * d) (polyScale m c p)

def polyMul : Polynomial → Polynomial → Polynomial
  | [], _ => []
  | (m, c) :: p, q => polyAdd (polyScale m c q) (polyMul p q)

def polyConj : Polynomial → Polynomial
  | [] => []
  | (m, c) :: p => insertCoeff (monomialConj m) c (polyConj p)

structure RationalNF where
  num : Polynomial
  den : Polynomial
  guards : Context

def rationalAdd (p q : RationalNF) : RationalNF :=
  if p.den = q.den then
    ⟨polyAdd p.num q.num, p.den, p.guards ++ q.guards⟩
  else
    ⟨polyAdd (polyMul p.num q.den) (polyMul q.num p.den),
      polyMul p.den q.den, p.guards ++ q.guards⟩

def rationalMul (p q : RationalNF) : RationalNF :=
  ⟨polyMul p.num q.num, polyMul p.den q.den, p.guards ++ q.guards⟩

/-- Every inverse contributes its original argument, in addition to all of its
recursive obligations. Conjugation retains those original nonzero obligations. -/
def normalize : Term → RationalNF
  | .var i => ⟨polyAtom ⟨i, false⟩, polyOne, []⟩
  | .zero => ⟨polyZero, polyOne, []⟩
  | .one => ⟨polyOne, polyOne, []⟩
  | .neg a => let p := normalize a; ⟨polyNeg p.num, p.den, p.guards⟩
  | .add a b => rationalAdd (normalize a) (normalize b)
  | .mul a b => rationalMul (normalize a) (normalize b)
  | .inv a => let p := normalize a; ⟨p.den, p.num, p.guards ++ [a]⟩
  | .conj a => let p := normalize a; ⟨polyConj p.num, polyConj p.den, p.guards⟩

def occurs (index : Nat) : Term → Bool
  | .var j => decide (index = j)
  | .zero | .one => false
  | .neg a | .inv a | .conj a => occurs index a
  | .add a b | .mul a b => occurs index a || occurs index b

def member (a : Term) : Context → Bool
  | [] => false
  | b :: bs => decide (a = b) || member a bs

def covers (context : Context) : Context → Bool
  | [] => true
  | a :: as => member a context && covers context as

def independent (index : Nat) : Context → Bool
  | [] => true
  | a :: as => !occurs index a && independent index as

def nonzeroPremises : Formula → Option Context
  | .nonzero a => some [a]
  | .conj a b => do return (← nonzeroPremises a) ++ (← nonzeroPremises b)
  | _ => none

def checkEq (context : Context) (a b : Term) : Bool :=
  let p := normalize a
  let q := normalize b
  covers context (p.guards ++ q.guards) &&
    decide (polyMul p.num q.den = polyMul q.num p.den)

/-- This deliberately bounded calculus handles guarded scalar identities.
Its universal rule checks that no current nonzero premise captures the binder. -/
def checkFormula (context : Context) : Formula → Bool
  | .eq a b => checkEq context a b
  | .nonzero a => member a context
  | .conj a b => checkFormula context a && checkFormula context b
  | .imp a b =>
      match nonzeroPremises a with
      | none => false
      | some guards => checkFormula (guards ++ context) b
  | .all i body => independent i context && checkFormula context body

inductive Proof where
  | normalize (formula : Formula)
  deriving DecidableEq, Repr

def infer : Proof → Option Formula
  | .normalize formula => if checkFormula [] formula then some formula else none

def check (proof : Proof) (formula : Formula) : Bool :=
  decide (infer proof = some formula)

def guardedInverse : Formula :=
  .all 0 (.imp (.nonzero (.var 0)) (.eq (.mul (.var 0) (.inv (.var 0))) .one))

theorem guardedInverse_accepted : check (.normalize guardedInverse) guardedInverse = true := by decide

theorem unguardedInverse_rejected :
    checkFormula [] (.eq (.mul (.var 0) (.inv (.var 0))) .one) = false := by decide

theorem capture_rejected :
    checkFormula [] (.imp (.nonzero (.var 0))
      (.all 0 (.eq (.mul (.var 0) (.inv (.var 0))) .one))) = false := by decide

theorem conjugate_product_accepted :
    checkFormula [] (.eq (.conj (.mul (.var 0) (.var 1)))
      (.mul (.conj (.var 1)) (.conj (.var 0)))) = true := by decide

theorem conjugate_inverse_guard_rejected :
    checkFormula [.var 0] (.eq (.conj (.inv (.var 0)))
      (.inv (.conj (.var 0)))) = false := by decide

theorem zero_denominator_rejected :
    checkFormula [] (.eq (.mul .zero (.inv .zero)) .one) = false := by decide

theorem nested_inverse_obligations_preserved :
    checkFormula [.inv (.var 0)]
      (.eq (.inv (.inv (.var 0))) (.var 0)) = false := by decide

theorem conjugate_guards (a : Term) :
    (normalize (.conj a)).guards = (normalize a).guards := rfl

theorem check_infers (p : Proof) (formula : Formula) (h : check p formula = true) :
    infer p = some formula := of_decide_eq_true h

theorem check_of_infers (p : Proof) (formula : Formula) (h : infer p = some formula) :
    check p formula = true := decide_eq_true h

end Concise.NativeGeometryCore
