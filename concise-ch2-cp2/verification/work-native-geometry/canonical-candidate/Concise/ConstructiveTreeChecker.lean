import Concise.OptionLeafCore
import Drk.Papers.Logicality.QuantifiedProofChecking

/-! Scratch replacement on exactly the existing native syntax and proof types.
Only the option-match leaf implementation changes. The equality bridges refer
to the inherited checker and therefore retain its declared axioms. This file
has Mathlib imports; an empty dependency set is not an import-independence claim. -/
namespace Concise.ConstructiveTreeChecker
open Drk.Logicality.NativeArithmetic

def checkClosedConstructive (e : Equation) : Bool :=
  Concise.OptionLeafCore.checkEq (closedValue e.1) (closedValue e.2)

def checkClosedNeConstructive (a b : ATerm) : Bool :=
  Concise.OptionLeafCore.checkNe (closedValue a) (closedValue b)

def inferAProofConstructive : AProof → Option Equation
  | .refl a => some (a, a)
  | .closed e => if checkClosedConstructive e then some e else none
  | .symm p => do
    let e ← inferAProofConstructive p
    return (e.2, e.1)
  | .trans p q => do
    let e ← inferAProofConstructive p
    let f ← inferAProofConstructive q
    if e.2 = f.1 then some (e.1, f.2) else none
  | .plus p q => do
    let e ← inferAProofConstructive p
    let f ← inferAProofConstructive q
    return (.plus e.1 f.1, .plus e.2 f.2)
  | .times p q => do
    let e ← inferAProofConstructive p
    let f ← inferAProofConstructive q
    return (.times e.1 f.1, .times e.2 f.2)
  | .inst i a p => do
    let e ← inferAProofConstructive p
    return substituteEquation i a e
  | .addComm a b => some (.plus a b, .plus b a)

def inferNProofConstructive : NProof → Option NFormula
  | .eq p => do let e ← inferAProofConstructive p; return .equal e.1 e.2
  | .neqClosed a b => if checkClosedNeConstructive a b then some (.neg (.equal a b)) else none
  | .conj p q => do return .conj (← inferNProofConstructive p) (← inferNProofConstructive q)
  | .disjLeft p ψ => do return .disj (← inferNProofConstructive p) ψ
  | .disjRight φ q => do return .disj φ (← inferNProofConstructive q)
  | .existsIntro i n body p => do
      let φ ← inferNProofConstructive p
      if φ = substituteNFormula i n body then some (.existsReg i body) else none
  | .allIntro i p => do return .neg (.existsReg i (.neg (← inferNProofConstructive p)))


theorem checkClosed_eq (e : Equation) : checkClosedConstructive e = checkClosed e := by
  cases ha : closedValue e.1 <;> cases hb : closedValue e.2 <;>
    simp [checkClosedConstructive, Concise.OptionLeafCore.checkEq, Concise.OptionLeafCore.checkPair, checkClosed, ha, hb]

theorem checkClosedNe_eq (a b : ATerm) : checkClosedNeConstructive a b = checkClosedNe a b := by
  cases ha : closedValue a <;> cases hb : closedValue b <;>
    simp [checkClosedNeConstructive, Concise.OptionLeafCore.checkNe, Concise.OptionLeafCore.checkPair, checkClosedNe, ha, hb]

theorem inferAProof_eq (p : AProof) : inferAProofConstructive p = inferAProof p := by
  induction p with
  | refl a => rfl
  | closed e => simp only [inferAProofConstructive, inferAProof, checkClosed_eq]
  | symm p ih => simp only [inferAProofConstructive, inferAProof, ih]
  | trans p q hp hq => simp only [inferAProofConstructive, inferAProof, hp, hq]
  | plus p q hp hq => simp only [inferAProofConstructive, inferAProof, hp, hq]
  | times p q hp hq => simp only [inferAProofConstructive, inferAProof, hp, hq]
  | inst i a p ih => simp only [inferAProofConstructive, inferAProof, ih]
  | addComm a b => rfl

theorem inferNProof_eq (p : NProof) : inferNProofConstructive p = inferNProof p := by
  induction p with
  | eq p => simp only [inferNProofConstructive, inferNProof, inferAProof_eq]
  | neqClosed a b => simp only [inferNProofConstructive, inferNProof, checkClosedNe_eq]
  | conj p q hp hq => simp only [inferNProofConstructive, inferNProof, hp, hq]
  | disjLeft p q hp => simp only [inferNProofConstructive, inferNProof, hp]
  | disjRight p q hq => simp only [inferNProofConstructive, inferNProof, hq]
  | existsIntro i n body p ih => simp only [inferNProofConstructive, inferNProof, ih]
  | allIntro i p ih => simp only [inferNProofConstructive, inferNProof, ih]

def checkNProofTreeConstructive (p : NProof) (φ : NFormula) : Bool :=
  decide (inferNProofConstructive p = some φ)

theorem accepted_exactly (p : NProof) (φ : NFormula) :
    checkNProofTreeConstructive p φ = true ↔ inferNProof p = some φ := by
  simp only [checkNProofTreeConstructive, inferNProof_eq, decide_eq_true_eq]

end Concise.ConstructiveTreeChecker
