import Concise.NativeIdealCore

/-! Executable guarded existence-and-uniqueness problems for a pair of scalars.
The equations, witnesses and ideal multipliers are syntax, with no semantic
truth field or distinguished theorem-name case in the checker. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeUniquePairCore
open NativeGeometryCore NativeIdealCore

structure Problem where
  parameters : List Nat
  leftIndex : Nat
  rightIndex : Nat
  guards : List Term
  premises : List Equation
  equations : List Equation

structure Certificate where
  leftWitness : Term
  rightWitness : Term
  existence : List (List Term)
  uniqueLeft : List Term
  uniqueRight : List Term

/-- Simultaneous replacement: inserted witness terms are not traversed again. -/
def substitute (i j : Nat) (left right : Term) : Term → Term
  | .var k => if k = i then left else if k = j then right else .var k
  | .zero => .zero
  | .one => .one
  | .neg t => .neg (substitute i j left right t)
  | .add a b => .add (substitute i j left right a) (substitute i j left right b)
  | .mul a b => .mul (substitute i j left right a) (substitute i j left right b)
  | .inv t => .inv (substitute i j left right t)
  | .conj t => .conj (substitute i j left right t)

def equationTerms : List Equation → List Term
  | [] => []
  | e :: es => e.1 :: e.2 :: equationTerms es

def scopeTerms (p : Problem) (c : Certificate) : List Term :=
  p.guards ++ equationTerms p.premises ++ [c.leftWitness, c.rightWitness]

def wellScoped (p : Problem) (c : Certificate) : Bool :=
  decide (p.leftIndex ≠ p.rightIndex) &&
    (p.parameters.all (fun k => decide (k ≠ p.leftIndex ∧ k ≠ p.rightIndex)) &&
      (independent p.leftIndex (scopeTerms p c) &&
        independent p.rightIndex (scopeTerms p c)))

/-- Every target equation receives exactly one ideal-combination certificate. -/
def checkExistence (p : Problem) (c : Certificate) : List Equation → List (List Term) → Bool
  | [], [] => true
  | e :: es, m :: ms =>
      NativeIdealCore.check p.guards p.premises m
        (substitute p.leftIndex p.rightIndex c.leftWitness c.rightWitness e.1)
        (substitute p.leftIndex p.rightIndex c.leftWitness c.rightWitness e.2) &&
      checkExistence p c es ms
  | _, _ => false

def check (c : Certificate) (p : Problem) : Bool :=
  wellScoped p c &&
    (checkExistence p c p.equations c.existence &&
      (NativeIdealCore.check p.guards (p.premises ++ p.equations) c.uniqueLeft
          (.var p.leftIndex) c.leftWitness &&
        NativeIdealCore.check p.guards (p.premises ++ p.equations) c.uniqueRight
          (.var p.rightIndex) c.rightWitness))

end Concise.NativeUniquePairCore
