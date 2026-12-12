import Drk.Papers.Logicality.TraceProofCoding

/-! Structural encoders for the entire inherited TraceProof/list syntax.
All seven tags, full payloads, and the zero/cons list format are unchanged.
There are no validity, binder, child-count, or inference guards in encoding.
The unconditional code equalities below compare every inherited tree/list.
This scratch module does not rewire existing witness constructors or membership.
The inherited syntax/lower encoders still import Mathlib; empty executable
axiom closures do not eliminate Lean/Nat or geometric semantic foundations. -/
namespace Concise.ConstructiveEncodersDraft
open Drk.Logicality.NativeArithmetic

mutual
  def encodeTraceProof : TraceProof → Nat
    | .base p => 7 * encodeNProof p
    | .closedNotLess k a b => 7 * Nat.pair k (encodeEquation (a, b)) + 1
    | .conj p q => 7 * Nat.pair (encodeTraceProof p) (encodeTraceProof q) + 2
    | .disjLeft p ψ => 7 * Nat.pair (encodeTraceProof p) (encodeNFormula ψ) + 3
    | .disjRight φ q => 7 * Nat.pair (encodeNFormula φ) (encodeTraceProof q) + 4
    | .existsIntro i n body p =>
        7 * Nat.pair i (Nat.pair n (Nat.pair (encodeNFormula body) (encodeTraceProof p))) + 5
    | .bounded i k bound row children =>
        7 * Nat.pair i (Nat.pair k (Nat.pair (encodeATerm bound)
          (Nat.pair (encodeNFormula row) (encodeTraceChildren children)))) + 6
  termination_by structural p => p

  def encodeTraceChildren : List TraceProof → Nat
    | [] => 0
    | p :: ps => Nat.pair (encodeTraceProof p) (encodeTraceChildren ps) + 1
  termination_by structural ps => ps
end

theorem encode_base (p : NProof) : encodeTraceProof (.base p) = 7 * encodeNProof p := rfl
theorem encode_closed (k : Nat) (a b : ATerm) : encodeTraceProof (.closedNotLess k a b) =
    7 * Nat.pair k (encodeEquation (a, b)) + 1 := rfl
theorem encode_conj (p q : TraceProof) : encodeTraceProof (.conj p q) =
    7 * Nat.pair (encodeTraceProof p) (encodeTraceProof q) + 2 := rfl
theorem encode_left (p : TraceProof) (ψ : NFormula) : encodeTraceProof (.disjLeft p ψ) =
    7 * Nat.pair (encodeTraceProof p) (encodeNFormula ψ) + 3 := rfl
theorem encode_right (φ : NFormula) (q : TraceProof) : encodeTraceProof (.disjRight φ q) =
    7 * Nat.pair (encodeNFormula φ) (encodeTraceProof q) + 4 := rfl
theorem encode_exists (i n : Nat) (body : NFormula) (p : TraceProof) :
    encodeTraceProof (.existsIntro i n body p) =
      7 * Nat.pair i (Nat.pair n (Nat.pair (encodeNFormula body) (encodeTraceProof p))) + 5 := rfl
theorem encode_bounded (i k : Nat) (bound : ATerm) (row : NFormula) (ps : List TraceProof) :
    encodeTraceProof (.bounded i k bound row ps) =
      7 * Nat.pair i (Nat.pair k (Nat.pair (encodeATerm bound)
        (Nat.pair (encodeNFormula row) (encodeTraceChildren ps)))) + 6 := rfl
theorem children_nil : encodeTraceChildren [] = 0 := rfl
theorem children_cons (p : TraceProof) (ps : List TraceProof) :
    encodeTraceChildren (p :: ps) = Nat.pair (encodeTraceProof p) (encodeTraceChildren ps) + 1 := rfl

/-- Exact inherited natural code for every tree, including inference-invalid syntax. -/
theorem encodeTraceProof_eq (p : TraceProof) :
    encodeTraceProof p = Drk.Logicality.NativeArithmetic.encodeTraceProof p := by
  refine TraceProof.rec
    (motive_1 := fun p => encodeTraceProof p = Drk.Logicality.NativeArithmetic.encodeTraceProof p)
    (motive_2 := fun ps => encodeTraceChildren ps = Drk.Logicality.NativeArithmetic.encodeTraceChildren ps)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p
  · intro q
    rw [encode_base, Drk.Logicality.NativeArithmetic.encodeTraceProof]
  · intro k a b
    rw [encode_closed, Drk.Logicality.NativeArithmetic.encodeTraceProof]
  · intro q r hq hr
    rw [encode_conj, Drk.Logicality.NativeArithmetic.encodeTraceProof, hq, hr]
  · intro q ψ hq
    rw [encode_left, Drk.Logicality.NativeArithmetic.encodeTraceProof, hq]
  · intro φ q hq
    rw [encode_right, Drk.Logicality.NativeArithmetic.encodeTraceProof, hq]
  · intro i n body q hq
    rw [encode_exists, Drk.Logicality.NativeArithmetic.encodeTraceProof, hq]
  · intro i k bound row ps hps
    rw [encode_bounded, Drk.Logicality.NativeArithmetic.encodeTraceProof, hps]
  · change encodeTraceChildren [] = Drk.Logicality.NativeArithmetic.encodeTraceChildren []
    rw [children_nil, Drk.Logicality.NativeArithmetic.encodeTraceChildren]
  · intro q qs hq hqs
    rw [children_cons, Drk.Logicality.NativeArithmetic.encodeTraceChildren, hq, hqs]

/-- Exact inherited list code, without any fixed length or generated-list premise. -/
theorem encodeTraceChildren_eq (ps : List TraceProof) :
    encodeTraceChildren ps = Drk.Logicality.NativeArithmetic.encodeTraceChildren ps := by
  induction ps with
  | nil => rw [children_nil, Drk.Logicality.NativeArithmetic.encodeTraceChildren]
  | cons p ps ih =>
      rw [children_cons, Drk.Logicality.NativeArithmetic.encodeTraceChildren, encodeTraceProof_eq, ih]

end Concise.ConstructiveEncodersDraft
