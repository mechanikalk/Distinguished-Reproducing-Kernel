import Concise.ConstructiveTreeChecker
import Drk.Papers.Logicality.TraceProofCoding

/-! Structural inference on the unchanged full TraceProof syntax. These
definitions explicitly select structural recursion instead of generated
size-decrease proofs; the equivalence proof uses the actual nested recursor. Numeric encoding/decoding and model semantics are not
replaced. Equality bridges to the inherited checker retain its axioms. -/
namespace Concise.ConstructiveTraceChecker
open Drk.Logicality.NativeArithmetic Concise.ConstructiveTreeChecker

private def closedCase (k : Nat) (a b : ATerm) : Option NFormula := do
  let m ← closedValue a
  let n ← closedValue b
  if n ≤ m then some (.neg (lessAt k a b)) else none

mutual
  def infer : TraceProof → Option NFormula
    | .base p => inferNProofConstructive p
    | .closedNotLess k a b => closedCase k a b
    | .conj p q => do return .conj (← infer p) (← infer q)
    | .disjLeft p ψ => do return .disj (← infer p) ψ
    | .disjRight φ q => do return .disj φ (← infer q)
    | .existsIntro i n body p => do
        let φ ← infer p
        if φ = substituteNFormula i n body then some (.existsReg i body) else none
    | .bounded i k bound row children => do
        let B ← closedValue bound
        if k ≠ i ∧ children.length = B + 1 ∧ checkChildren i row 0 children = true
        then some (boundedAt i k bound row) else none
  termination_by structural p => p

  def checkChildren (i : Nat) (row : NFormula) (start : Nat) : List TraceProof → Bool
    | [] => true
    | p :: ps => decide (infer p = some (substituteNFormula i start row)) &&
        checkChildren i row (start + 1) ps
  termination_by structural ps => ps
end

theorem infer_base (p : NProof) : infer (.base p) = inferNProofConstructive p := rfl
theorem infer_closed (k : Nat) (a b : ATerm) : infer (.closedNotLess k a b) = closedCase k a b := rfl
theorem infer_conj (p q : TraceProof) :
    infer (.conj p q) = (do return .conj (← infer p) (← infer q)) := rfl
theorem infer_left (p : TraceProof) (ψ : NFormula) :
    infer (.disjLeft p ψ) = (do return .disj (← infer p) ψ) := rfl
theorem infer_right (φ : NFormula) (q : TraceProof) :
    infer (.disjRight φ q) = (do return .disj φ (← infer q)) := rfl
theorem infer_exists (i n : Nat) (body : NFormula) (p : TraceProof) :
    infer (.existsIntro i n body p) = (do
      let φ ← infer p
      if φ = substituteNFormula i n body then some (.existsReg i body) else none) := rfl
theorem infer_bounded (i k : Nat) (bound : ATerm) (row : NFormula) (ps : List TraceProof) :
    infer (.bounded i k bound row ps) = (do
      let B ← closedValue bound
      if k ≠ i ∧ ps.length = B + 1 ∧ checkChildren i row 0 ps = true
      then some (boundedAt i k bound row) else none) := rfl
theorem children_nil (i : Nat) (row : NFormula) (start : Nat) :
    checkChildren i row start [] = true := rfl
theorem children_cons (i : Nat) (row : NFormula) (start : Nat) (p : TraceProof) (ps : List TraceProof) :
    checkChildren i row start (p :: ps) =
      (decide (infer p = some (substituteNFormula i start row)) &&
        checkChildren i row (start + 1) ps) := rfl

/-- Exact inferred conclusion, including rejection, for every original tree. -/
theorem infer_eq (p : TraceProof) : infer p = inferTraceProof p := by
  refine TraceProof.rec (motive_1 := fun p => infer p = inferTraceProof p)
    (motive_2 := fun ps => ∀ i row start, checkChildren i row start ps = checkTraceChildren i row start ps)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p
  · intro q
    rw [infer_base, inferTraceProof_base, inferNProof_eq]
  · intro k a b
    rw [infer_closed, inferTraceProof]
    rfl
  · intro q r hq hr
    rw [infer_conj, inferTraceProof, hq, hr]
  · intro q ψ hq
    rw [infer_left, inferTraceProof, hq]
  · intro φ q hq
    rw [infer_right, inferTraceProof, hq]
  · intro i n body q hq
    rw [infer_exists, inferTraceProof, hq]
  · intro i k bound row ps hps
    rw [infer_bounded, inferTraceProof, hps]
  · intro i row start
    rw [children_nil, checkTraceChildren]
  · intro q qs hq hqs i row start
    rw [children_cons, checkTraceChildren, hq, hqs]

theorem children_eq (i : Nat) (row : NFormula) (start : Nat) (ps : List TraceProof) :
    checkChildren i row start ps = checkTraceChildren i row start ps := by
  induction ps generalizing start with
  | nil => rw [children_nil, checkTraceChildren]
  | cons p ps ih => rw [children_cons, checkTraceChildren, infer_eq, ih]

def check (p : TraceProof) (φ : NFormula) : Bool := decide (infer p = some φ)

theorem check_eq (p : TraceProof) (φ : NFormula) : check p φ = checkTraceProof p φ := by
  simp only [check, checkTraceProof, infer_eq]

theorem accepted_exactly (p : TraceProof) (φ : NFormula) :
    check p φ = true ↔ inferTraceProof p = some φ := by
  simp only [check, infer_eq, decide_eq_true_eq]

end Concise.ConstructiveTraceChecker
