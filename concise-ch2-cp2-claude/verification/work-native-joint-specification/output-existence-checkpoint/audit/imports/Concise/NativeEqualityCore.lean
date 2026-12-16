import Concise.NativeIdealCore

/-! Explicit equality derivations extend polynomial certificates with total
function congruence. In particular, inversion preserves equality even at zero;
no cancellation or unguarded rational normalization is introduced. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeEqualityCore
open NativeGeometryCore NativeIdealCore

inductive Proof where
  | premise (index : Nat)
  | ideal (left right : Term) (multipliers : List Term)
  | refl (term : Term)
  | symm (proof : Proof)
  | trans (first second : Proof)
  | neg (proof : Proof)
  | add (left right : Proof)
  | mul (left right : Proof)
  | inv (proof : Proof)
  | conj (proof : Proof)

def unary (f : Term → Term) : Option Equation → Option Equation
  | none => none
  | some e => some (f e.1, f e.2)

def binary (f : Term → Term → Term) : Option Equation → Option Equation → Option Equation
  | some e, some d => some (f e.1 d.1, f e.2 d.2)
  | _, _ => none

def join : Option Equation → Option Equation → Option Equation
  | some e, some d => if e.2 = d.1 then some (e.1, d.2) else none
  | _, _ => none

/-- Explicit recursion avoids the standard indexed lookup's generated sparse
case eliminator in the executable core's axiom dependency graph. -/
def lookup : Nat → List Equation → Option Equation
  | _, [] => none
  | 0, e :: _ => some e
  | i + 1, _ :: es => lookup i es

def infer (guards : Context) (equations : List Equation) : Proof → Option Equation
  | .premise i => lookup i equations
  | .ideal a b multipliers =>
      if NativeIdealCore.check guards equations multipliers a b then some (a, b) else none
  | .refl t => some (t, t)
  | .symm p => (infer guards equations p).map (fun e => (e.2, e.1))
  | .trans p q => join (infer guards equations p) (infer guards equations q)
  | .neg p => unary .neg (infer guards equations p)
  | .add p q => binary .add (infer guards equations p) (infer guards equations q)
  | .mul p q => binary .mul (infer guards equations p) (infer guards equations q)
  | .inv p => unary .inv (infer guards equations p)
  | .conj p => unary .conj (infer guards equations p)

def check (guards : Context) (equations : List Equation) (proof : Proof)
    (left right : Term) : Bool := decide (infer guards equations proof = some (left, right))

def cube (t : Term) : Term := .mul (.mul t t) t

def cubeProof (p : Proof) : Proof := .mul (.mul p p) p

def kernel (compact : Bool) (t : Term) : Term :=
  if compact then cube (.add .one t) else .inv (cube (.add .one (.neg t)))

def kernelProof (compact : Bool) (p : Proof) : Proof :=
  if compact then cubeProof (.add (.refl .one) p)
  else .inv (cubeProof (.add (.refl .one) (.neg p)))

theorem inverse_congruence_accepted :
    check [] [(.var 0, .var 1)] (.inv (.premise 0)) (.inv (.var 0)) (.inv (.var 1)) = true := by
  decide

theorem singular_inverse_accepted :
    check [] [] (.inv (.refl .zero)) (.inv .zero) (.inv .zero) = true := by decide

theorem missing_premise_rejected :
    check [] [] (.inv (.premise 0)) (.inv (.var 0)) (.inv (.var 1)) = false := by decide

theorem mismatched_transitivity_rejected :
    check [] [] (.trans (.refl (.var 0)) (.refl (.var 1))) (.var 0) (.var 1) = false := by decide

theorem false_inverse_equation_rejected :
    check [] [] (.inv (.refl .zero)) (.inv .zero) .one = false := by decide

theorem compact_kernel_congruence_accepted :
    check [] [(.var 0, .var 1)] (kernelProof true (.premise 0))
      (kernel true (.var 0)) (kernel true (.var 1)) = true := by decide

theorem noncompact_kernel_congruence_accepted :
    check [] [(.var 0, .var 1)] (kernelProof false (.premise 0))
      (kernel false (.var 0)) (kernel false (.var 1)) = true := by decide

end Concise.NativeEqualityCore
