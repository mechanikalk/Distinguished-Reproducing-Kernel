import Concise
import Lean

/-! Proof-only replacements. The elaborator retrieves the exact historical type,
    without taking any part of the proof. The separate kernel run keeps every
    definition and constructor unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option backward.match.sparseCases false
set_option linter.all false

namespace Concise.DecoderRepair
open Lean Elab Term Meta in
elab "formerType% " n:ident : term => do
  return (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo n)).type

universe u_1

theorem successor : formerType% Nat.succ_ne_zero :=
  fun _ h => Nat.noConfusion h

theorem division : formerType% Nat.div_lt_self := by
  intro n k hn hk
  cases h : n / k with
  | zero => exact hn
  | succ q =>
    have pos : 0 < k := Nat.lt_trans (Nat.succ_pos 0) hk
    have step := ConstructiveRoundtrip.division_decomposition n k pos
    rw [h] at step
    have inc := Nat.mul_lt_mul_of_pos_right hk (Nat.succ_pos q)
    rw [Nat.one_mul] at inc
    have s := Nat.lt_of_lt_of_le inc (Nat.le_add_right _ (n % k))
    rw [step] at s
    exact s

open Drk.Logicality.NativeArithmetic

theorem traceLeft (a b : Nat) : a < 1 + a + b :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.succ_pos _)) (Nat.le_add_right _ _)

theorem traceRight (a b : Nat) : b < 1 + a + b :=
  Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _))

theorem traceEnd (a b c d : Nat) : d < 1 + a + b + c + d :=
  Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (Nat.succ_pos _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

theorem traceList (ps : List TraceProof) : sizeOf ps = TraceProof._sizeOf_2 ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (Nat.add (1+sizeOf p)) ih

theorem traceBound (a b c d : Nat) (ps : List TraceProof) :
    sizeOf ps < 1 + a + b + c + d + TraceProof._sizeOf_2 ps := by
  rw [traceList]
  exact Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (Nat.succ_pos _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))

theorem encode1 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_1 :=
  fun p q => traceLeft (sizeOf p) (sizeOf q)

theorem encode2 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_2 :=
  fun p q => traceRight (sizeOf p) (sizeOf q)

theorem encode3 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_3 :=
  fun p ψ => traceLeft (sizeOf p) (sizeOf ψ)

theorem encode4 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_4 :=
  fun φ q => traceRight (sizeOf φ) (sizeOf q)

theorem encode5 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_5 :=
  fun i n body p => traceEnd (sizeOf i) (sizeOf n) (sizeOf body) (sizeOf p)

theorem encode6 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_6 :=
  fun i k b r ps => traceBound (sizeOf i) (sizeOf k) (sizeOf b) (sizeOf r) ps

theorem encode7 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_7 :=
  fun p ps => traceLeft (sizeOf p) (sizeOf ps)

theorem encode8 : formerType% Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_8 :=
  fun p ps => traceRight (sizeOf p) (sizeOf ps)

theorem infer1 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_1 :=
  fun p q => traceLeft (sizeOf p) (sizeOf q)

theorem infer2 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_2 :=
  fun p q => traceRight (sizeOf p) (sizeOf q)

theorem infer3 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_3 :=
  fun p ψ => traceLeft (sizeOf p) (sizeOf ψ)

theorem infer4 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_4 :=
  fun φ q => traceRight (sizeOf φ) (sizeOf q)

theorem infer5 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_5 :=
  fun i n body p => traceEnd (sizeOf i) (sizeOf n) (sizeOf body) (sizeOf p)

theorem infer6 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_6 :=
  fun i k b r ps => traceBound (sizeOf i) (sizeOf k) (sizeOf b) (sizeOf r) ps

theorem infer7 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_7 :=
  fun _ _ _ p ps => traceLeft (sizeOf p) (sizeOf ps)

theorem infer8 : formerType% Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_8 :=
  fun _ _ _ p ps => traceRight (sizeOf p) (sizeOf ps)

/-! Every child address lies below its parent. The square-root bound follows
from the existing constructive integer square root. Both coordinates of
unpairing are either the root or remainders bounded by the input. -/

theorem rootBound (n : Nat) : Nat.sqrt n ≤ n := by
  have k := ConstructiveRoundtrip.sqrt_lower n
  cases h : Nat.sqrt n with
  | zero => exact Nat.zero_le n
  | succ q =>
    rw [h] at k
    have j := Nat.mul_le_mul_right (q+1) (Nat.succ_pos q)
    rw [Nat.one_mul] at j
    exact Nat.le_trans j k

theorem coordinates (n : Nat) : n.unpair.1 ≤ n ∧ n.unpair.2 ≤ n := by
  delta Nat.unpair
  dsimp only
  by_cases h : n - n.sqrt * n.sqrt < n.sqrt
  · rw [if_pos h]
    exact ⟨Nat.sub_le _ _,rootBound n⟩
  · rw [if_neg h]
    exact ⟨rootBound n,Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)⟩

theorem firstChild {n k : Nat} (h : k < n) : k.unpair.1 < n :=
  Nat.lt_of_le_of_lt (coordinates k).1 h

theorem nextChild {n k : Nat} (h : k < n) : k.unpair.2 < n :=
  Nat.lt_of_le_of_lt (coordinates k).2 h

theorem decrease {n k t : Nat} (tag : n % k = t) (nonzero : t ≠ 0)
    (base : 1 < k) : n / k < n := by
  apply division _ base
  apply Nat.pos_of_ne_zero
  intro eq
  subst n
  exact nonzero (tag.symm.trans (Nat.zero_mod k))

theorem predecessor {n : Nat} (h : n ≠ 0) : n - 1 < n :=
  Nat.sub_lt (Nat.pos_of_ne_zero h) (Nat.succ_pos 0)

theorem decode01 : formerType% Drk.Logicality.NativeArithmetic.decodeAProof._proof_1 :=
  fun _ h => decrease h (by decide) (by decide)

theorem decode02 : formerType% Drk.Logicality.NativeArithmetic.decodeAProof._proof_2 :=
  fun _ h => firstChild (decrease h (by decide) (by decide))

theorem decode03 : formerType% Drk.Logicality.NativeArithmetic.decodeAProof._proof_3 :=
  fun _ h => nextChild (decrease h (by decide) (by decide))

theorem decode04 : formerType% Drk.Logicality.NativeArithmetic.decodeAProof._proof_4 :=
  fun _ h => firstChild (decrease h (by decide) (by decide))

theorem decode05 : formerType% Drk.Logicality.NativeArithmetic.decodeAProof._proof_5 :=
  fun _ h => nextChild (decrease h (by decide) (by decide))

theorem decode06 : formerType% Drk.Logicality.NativeArithmetic.decodeAProof._proof_6 :=
  fun _ h => firstChild (decrease h (by decide) (by decide))

theorem decode07 : formerType% Drk.Logicality.NativeArithmetic.decodeAProof._proof_7 :=
  fun _ h => nextChild (decrease h (by decide) (by decide))

theorem decode08 : formerType% Drk.Logicality.NativeArithmetic.decodeAProof._proof_8 :=
  fun _ h => nextChild (nextChild (decrease h (by decide) (by decide)))

theorem decode09 : formerType% Drk.Logicality.NativeArithmetic.decodeATerm._proof_1 :=
  fun _ h => firstChild (decrease h (by decide) (by decide))

theorem decode10 : formerType% Drk.Logicality.NativeArithmetic.decodeATerm._proof_2 :=
  fun _ h => nextChild (decrease h (by decide) (by decide))

theorem decode11 : formerType% Drk.Logicality.NativeArithmetic.decodeATerm._proof_3 :=
  fun _ h => firstChild (decrease h (by decide) (by decide))

theorem decode12 : formerType% Drk.Logicality.NativeArithmetic.decodeATerm._proof_4 :=
  fun _ h => nextChild (decrease h (by decide) (by decide))

theorem decode13 : formerType% Drk.Logicality.NativeArithmetic.decodeNFormula._proof_1 :=
  fun _ h => firstChild (decrease h (by decide) (by decide))

theorem decode14 : formerType% Drk.Logicality.NativeArithmetic.decodeNFormula._proof_2 :=
  fun _ h => nextChild (decrease h (by decide) (by decide))

theorem decode15 : formerType% Drk.Logicality.NativeArithmetic.decodeNFormula._proof_3 :=
  fun _ h => firstChild (decrease h (by decide) (by decide))

theorem decode16 : formerType% Drk.Logicality.NativeArithmetic.decodeNFormula._proof_4 :=
  fun _ h => nextChild (decrease h (by decide) (by decide))

theorem decode17 : formerType% Drk.Logicality.NativeArithmetic.decodeNFormula._proof_5 :=
  fun _ h => decrease h (by decide) (by decide)

theorem decode18 : formerType% Drk.Logicality.NativeArithmetic.decodeNFormula._proof_6 :=
  fun _ h => nextChild (decrease h (by decide) (by decide))

theorem decode19 : formerType% Drk.Logicality.NativeArithmetic.decodeNProof._proof_1 :=
  fun _ h => firstChild (decrease h (by decide) (by decide))

theorem decode20 : formerType% Drk.Logicality.NativeArithmetic.decodeNProof._proof_2 :=
  fun _ h => nextChild (decrease h (by decide) (by decide))

theorem decode21 : formerType% Drk.Logicality.NativeArithmetic.decodeNProof._proof_3 :=
  fun _ h => firstChild (decrease h (by decide) (by decide))

theorem decode22 : formerType% Drk.Logicality.NativeArithmetic.decodeNProof._proof_4 :=
  fun _ h => nextChild (decrease h (by decide) (by decide))

theorem decode23 : formerType% Drk.Logicality.NativeArithmetic.decodeNProof._proof_5 :=
  fun _ h => nextChild (nextChild (nextChild (decrease h (by decide) (by decide))))

theorem decode24 : formerType% Drk.Logicality.NativeArithmetic.decodeNProof._proof_6 :=
  fun _ h => nextChild (decrease h (by decide) (by decide))

theorem decode25 : formerType% Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_1 :=
  fun _ h => firstChild (decrease h (by decide) (by decide))

theorem decode26 : formerType% Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_2 :=
  fun _ h => nextChild (decrease h (by decide) (by decide))

theorem decode27 : formerType% Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_3 :=
  fun _ h => firstChild (decrease h (by decide) (by decide))

theorem decode28 : formerType% Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_4 :=
  fun _ h => nextChild (decrease h (by decide) (by decide))

theorem decode29 : formerType% Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_5 :=
  fun _ h => nextChild (nextChild (nextChild (decrease h (by decide) (by decide))))

theorem decode30 : formerType% Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_6 :=
  fun _ h => nextChild (nextChild (nextChild (nextChild (decrease h (by decide) (by decide)))))

theorem decode31 : formerType% Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_7 :=
  fun _ h => firstChild (predecessor h)

theorem decode32 : formerType% Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_8 :=
  fun _ h => nextChild (predecessor h)

/- Pointwise comparison of two recursion budgets. The step below is
   definitionally the historical well-founded step. -/
def termStep (n : Nat) (rec : ∀ x : Nat, x < n → Option ATerm) : Option ATerm :=
  if _h : n % 4 = 0 then some (.lit (n / 4))
  else if _h : n % 4 = 1 then some (.ref (n / 4))
  else if h : n % 4 = 2 then do
    let a ← rec (n / 4).unpair.1 (decode09 n h)
    let b ← rec (n / 4).unpair.2 (decode10 n h)
    return .plus a b
  else if h : n % 4 = 3 then do
    let a ← rec (n / 4).unpair.1 (decode11 n h)
    let b ← rec (n / 4).unpair.2 (decode12 n h)
    return .times a b
  else none

theorem adequate (f g n : Nat) (h : n < f) (k : n < g) :
    ConstructiveCodecs.decodeATermFuel f n =
      WellFounded.Nat.fix.go (motive := fun _ => Option ATerm) (fun x : Nat => x) termStep g n k := by
  induction f generalizing g n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ k)
    | succ g =>
      let recCall := fun (x : Nat) (hx : x < n) =>
        WellFounded.Nat.fix.go (motive := fun _ => Option ATerm) (fun t : Nat => t)
          termStep g x (Nat.lt_of_lt_of_le hx (Nat.le_of_lt_succ k))
      change _ = termStep n recCall
      rw [ConstructiveCodecs.decodeATermFuel]
      unfold termStep
      by_cases h0 : n % 4 = 0
      · rw [if_pos h0,dif_pos h0]
      rw [if_neg h0,dif_neg h0]
      by_cases h1 : n % 4 = 1
      · rw [if_pos h1,dif_pos h1]
      rw [if_neg h1,dif_neg h1]
      have align (x : Nat) (hx : x < n) :
          ConstructiveCodecs.decodeATermFuel f x = recCall x hx :=
        ih _ _ (Nat.lt_of_lt_of_le hx (Nat.le_of_lt_succ h)) _
      by_cases h2 : n % 4 = 2
      · rw [if_pos h2,dif_pos h2,align _ (decode09 n h2),align _ (decode10 n h2)]
      rw [if_neg h2,dif_neg h2]
      by_cases h3 : n % 4 = 3
      · rw [if_pos h3,dif_pos h3,align _ (decode11 n h3),align _ (decode12 n h3)]
      rw [if_neg h3,dif_neg h3]

theorem fuelTerm : formerType% Concise.ConstructiveCodecs.decodeATermFuel_eq := by
  intro f n h
  delta Drk.Logicality.NativeArithmetic.decodeATerm WellFounded.Nat.fix
  exact adequate f _ n h _

theorem termAll : formerType% Concise.ConstructiveCodecs.decodeATerm_eq :=
  fun n => fuelTerm (n + 1) n (Nat.lt_succ_self n)

theorem equationAll : formerType% Concise.ConstructiveCodecs.decodeEquation_eq :=
  fun n => congrArg₂ (fun a b : Option ATerm => do return (← a, ← b))
      (termAll n.unpair.1) (termAll n.unpair.2)

def FormulaStep (n : Nat) (rec : ∀ x : Nat, x < n → Option NFormula) : Option NFormula :=
  if h : n % 5 = 0 then do
    let e ← decodeEquation (n / 5)
    return .equal e.1 e.2
  else if h : n % 5 = 1 then do
    let a ← rec (Nat.unpair (n / 5)).1 (decode13 n h)
    let b ← rec (Nat.unpair (n / 5)).2 (decode14 n h)
    return .conj a b
  else if h : n % 5 = 2 then do
    let a ← rec (Nat.unpair (n / 5)).1 (decode15 n h)
    let b ← rec (Nat.unpair (n / 5)).2 (decode16 n h)
    return .disj a b
  else if h : n % 5 = 3 then do
    let a ← rec (n / 5) (decode17 n h)
    return .neg a
  else if h : n % 5 = 4 then do
    let body ← rec (Nat.unpair (n / 5)).2 (decode18 n h)
    return .existsReg (Nat.unpair (n / 5)).1 body
  else none

theorem budgetFormula (f g n : Nat) (h : n < f) (k : n < g) :
    ConstructiveCodecs.decodeNFormulaFuel f n =
      WellFounded.Nat.fix.go (motive := fun _ => Option NFormula) (fun x : Nat => x) FormulaStep g n k := by
  induction f generalizing g n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ k)
    | succ g =>
      let recCall := fun (x : Nat) (hx : x < n) =>
        WellFounded.Nat.fix.go (motive := fun _ => Option NFormula) (fun t : Nat => t)
          FormulaStep g x (Nat.lt_of_lt_of_le hx (Nat.le_of_lt_succ k))
      change _ = FormulaStep n recCall
      rw [ConstructiveCodecs.decodeNFormulaFuel]
      unfold FormulaStep
      have align (x : Nat) (hx : x < n) :
          ConstructiveCodecs.decodeNFormulaFuel f x = recCall x hx :=
        ih _ _ (Nat.lt_of_lt_of_le hx (Nat.le_of_lt_succ h)) _
      by_cases h0 : n % 5 = 0
      · rw [if_pos h0,dif_pos h0,equationAll]
      rw [if_neg h0,dif_neg h0]
      by_cases h1 : n % 5 = 1
      · rw [if_pos h1,dif_pos h1,align _ (decode13 n h1),align _ (decode14 n h1)]
      rw [if_neg h1,dif_neg h1]
      by_cases h2 : n % 5 = 2
      · rw [if_pos h2,dif_pos h2,align _ (decode15 n h2),align _ (decode16 n h2)]
      rw [if_neg h2,dif_neg h2]
      by_cases h3 : n % 5 = 3
      · rw [if_pos h3,dif_pos h3,align _ (decode17 n h3)]
      rw [if_neg h3,dif_neg h3]
      by_cases h4 : n % 5 = 4
      · rw [if_pos h4,dif_pos h4,align _ (decode18 n h4)]
      rw [if_neg h4,dif_neg h4]

theorem fuelFormula : formerType% Concise.ConstructiveCodecs.decodeNFormulaFuel_eq := by
  intro f n h
  delta Drk.Logicality.NativeArithmetic.decodeNFormula WellFounded.Nat.fix
  exact budgetFormula f _ n h _

theorem FormulaAll : formerType% Concise.ConstructiveCodecs.decodeNFormula_eq :=
  fun n => fuelFormula (n + 1) n (Nat.lt_succ_self n)


def AProofStep (n : Nat) (rec : ∀ x : Nat, x < n → Option AProof) : Option AProof :=
  if h : n % 8 = 0 then do return .refl (← decodeATerm (n / 8))
  else if h : n % 8 = 1 then do return .closed (← decodeEquation (n / 8))
  else if h : n % 8 = 2 then do return .symm (← rec (n / 8) (decode01 n h))
  else if h : n % 8 = 3 then do
    let p ← rec (Nat.unpair (n / 8)).1 (decode02 n h)
    let q ← rec (Nat.unpair (n / 8)).2 (decode03 n h)
    return .trans p q
  else if h : n % 8 = 4 then do
    let p ← rec (Nat.unpair (n / 8)).1 (decode04 n h)
    let q ← rec (Nat.unpair (n / 8)).2 (decode05 n h)
    return .plus p q
  else if h : n % 8 = 5 then do
    let p ← rec (Nat.unpair (n / 8)).1 (decode06 n h)
    let q ← rec (Nat.unpair (n / 8)).2 (decode07 n h)
    return .times p q
  else if h : n % 8 = 6 then do
    let a ← decodeATerm (Nat.unpair (Nat.unpair (n / 8)).2).1
    let p ← rec (Nat.unpair (Nat.unpair (n / 8)).2).2 (decode08 n h)
    return .inst (Nat.unpair (n / 8)).1 a p
  else if h : n % 8 = 7 then do
    let e ← decodeEquation (n / 8)
    return .addComm e.1 e.2
  else none

theorem budgetAProof (f g n : Nat) (h : n < f) (k : n < g) :
    ConstructiveCodecs.decodeAProofFuel f n =
      WellFounded.Nat.fix.go (motive := fun _ => Option AProof) (fun x : Nat => x) AProofStep g n k := by
  induction f generalizing g n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ k)
    | succ g =>
      let recCall := fun (x : Nat) (hx : x < n) =>
        WellFounded.Nat.fix.go (motive := fun _ => Option AProof) (fun t : Nat => t)
          AProofStep g x (Nat.lt_of_lt_of_le hx (Nat.le_of_lt_succ k))
      change _ = AProofStep n recCall
      rw [ConstructiveCodecs.decodeAProofFuel]
      unfold AProofStep
      have align (x : Nat) (hx : x < n) :
          ConstructiveCodecs.decodeAProofFuel f x = recCall x hx :=
        ih _ _ (Nat.lt_of_lt_of_le hx (Nat.le_of_lt_succ h)) _
      by_cases h0 : n % 8 = 0
      · rw [if_pos h0,dif_pos h0,termAll]
      rw [if_neg h0,dif_neg h0]
      by_cases h1 : n % 8 = 1
      · rw [if_pos h1,dif_pos h1,equationAll]
      rw [if_neg h1,dif_neg h1]
      by_cases h2 : n % 8 = 2
      · rw [if_pos h2,dif_pos h2,align _ (decode01 n h2)]
      rw [if_neg h2,dif_neg h2]
      by_cases h3 : n % 8 = 3
      · rw [if_pos h3,dif_pos h3,align _ (decode02 n h3),align _ (decode03 n h3)]
      rw [if_neg h3,dif_neg h3]
      by_cases h4 : n % 8 = 4
      · rw [if_pos h4,dif_pos h4,align _ (decode04 n h4),align _ (decode05 n h4)]
      rw [if_neg h4,dif_neg h4]
      by_cases h5 : n % 8 = 5
      · rw [if_pos h5,dif_pos h5,align _ (decode06 n h5),align _ (decode07 n h5)]
      rw [if_neg h5,dif_neg h5]
      by_cases h6 : n % 8 = 6
      · rw [if_pos h6,dif_pos h6,termAll,align _ (decode08 n h6)]
      rw [if_neg h6,dif_neg h6]
      by_cases h7 : n % 8 = 7
      · rw [if_pos h7,dif_pos h7,equationAll]
      rw [if_neg h7,dif_neg h7]

theorem fuelAProof : formerType% Concise.ConstructiveCodecs.decodeAProofFuel_eq := by
  intro f n h
  delta Drk.Logicality.NativeArithmetic.decodeAProof WellFounded.Nat.fix
  exact budgetAProof f _ n h _

theorem AProofAll : formerType% Concise.ConstructiveCodecs.decodeAProof_eq :=
  fun n => fuelAProof (n + 1) n (Nat.lt_succ_self n)


def NProofStep (n : Nat) (rec : ∀ x : Nat, x < n → Option NProof) : Option NProof :=
  if h : n % 7 = 0 then do return .eq (← decodeAProof (n / 7))
  else if h : n % 7 = 1 then do
    let e ← decodeEquation (n / 7); return .neqClosed e.1 e.2
  else if h : n % 7 = 2 then do
    return .conj (← rec (n / 7).unpair.1 (decode19 n h))
      (← rec (n / 7).unpair.2 (decode20 n h))
  else if h : n % 7 = 3 then do
    return .disjLeft (← rec (n / 7).unpair.1 (decode21 n h))
      (← decodeNFormula (n / 7).unpair.2)
  else if h : n % 7 = 4 then do
    return .disjRight (← decodeNFormula (n / 7).unpair.1)
      (← rec (n / 7).unpair.2 (decode22 n h))
  else if h : n % 7 = 5 then do
    return .existsIntro (n / 7).unpair.1 (n / 7).unpair.2.unpair.1
      (← decodeNFormula (n / 7).unpair.2.unpair.2.unpair.1)
      (← rec (n / 7).unpair.2.unpair.2.unpair.2 (decode23 n h))
  else if h : n % 7 = 6 then do
    return .allIntro (n / 7).unpair.1 (← rec (n / 7).unpair.2 (decode24 n h))
  else none

theorem budgetNProof (f g n : Nat) (h : n < f) (k : n < g) :
    ConstructiveCodecs.decodeNProofFuel f n =
      WellFounded.Nat.fix.go (motive := fun _ => Option NProof) (fun x : Nat => x) NProofStep g n k := by
  induction f generalizing g n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ k)
    | succ g =>
      let recCall := fun (x : Nat) (hx : x < n) =>
        WellFounded.Nat.fix.go (motive := fun _ => Option NProof) (fun t : Nat => t)
          NProofStep g x (Nat.lt_of_lt_of_le hx (Nat.le_of_lt_succ k))
      change _ = NProofStep n recCall
      rw [ConstructiveCodecs.decodeNProofFuel]
      unfold NProofStep
      have align (x : Nat) (hx : x < n) :
          ConstructiveCodecs.decodeNProofFuel f x = recCall x hx :=
        ih _ _ (Nat.lt_of_lt_of_le hx (Nat.le_of_lt_succ h)) _
      by_cases h0 : n % 7 = 0
      · rw [if_pos h0,dif_pos h0,AProofAll]
      rw [if_neg h0,dif_neg h0]
      by_cases h1 : n % 7 = 1
      · rw [if_pos h1,dif_pos h1,equationAll]
      rw [if_neg h1,dif_neg h1]
      by_cases h2 : n % 7 = 2
      · rw [if_pos h2,dif_pos h2,align _ (decode19 n h2),align _ (decode20 n h2)]
      rw [if_neg h2,dif_neg h2]
      by_cases h3 : n % 7 = 3
      · rw [if_pos h3,dif_pos h3,FormulaAll,align _ (decode21 n h3)]
      rw [if_neg h3,dif_neg h3]
      by_cases h4 : n % 7 = 4
      · rw [if_pos h4,dif_pos h4,FormulaAll,align _ (decode22 n h4)]
      rw [if_neg h4,dif_neg h4]
      by_cases h5 : n % 7 = 5
      · rw [if_pos h5,dif_pos h5,FormulaAll,align _ (decode23 n h5)]
      rw [if_neg h5,dif_neg h5]
      by_cases h6 : n % 7 = 6
      · rw [if_pos h6,dif_pos h6,align _ (decode24 n h6)]
      rw [if_neg h6,dif_neg h6]

theorem fuelNProof : formerType% Concise.ConstructiveCodecs.decodeNProofFuel_eq := by
  intro f n h
  delta Drk.Logicality.NativeArithmetic.decodeNProof WellFounded.Nat.fix
  exact budgetNProof f _ n h _

theorem NProofAll : formerType% Concise.ConstructiveCodecs.decodeNProof_eq :=
  fun n => fuelNProof (n + 1) n (Nat.lt_succ_self n)


/-! The fixed core certificates give these historical conclusions directly.
    No arbitrary legacy acceptance implication is assumed. -/

theorem permutation : formerType% Concise.CubicSolution.permutation_of_accepted :=
  fun _ _ => CompactCubicCore.multiplication_normalizes

open PolynomialSemanticsCore

theorem identity : formerType% Concise.CubicSolution.identity_of_accepted :=
  fun I x y q h => (evaluate_expanded I x y).symm.trans
    ((evaluate_perm I x y (permutation q h)).trans (evaluate_inflate I x y CompactCubicCore.table))

open CubicCheckerCore

theorem jointProduct : formerType% Concise.ProductSolution.joint_formulas_of_accepted :=
  fun _ _ => check_sound _ _ ProductSolution.jointCore_accepted

theorem jointIncidence : formerType% Concise.IncidenceSolution.joint_formulas_of_accepted :=
  fun _ _ => check_sound _ _ IncidenceSolution.jointCore_accepted

theorem jointSignedIncidence : formerType% Concise.SignedIncidenceSolution.joint_formulas_of_accepted :=
  by
    intro _ _
    have h := check_sound _ _ SignedIncidenceSolution.jointCore_accepted
    exact ⟨h.1.1,h.1.2,h.2⟩

theorem jointFieldIncidence : formerType% Concise.FieldIncidenceSolution.joint_formulas_of_accepted :=
  fun _ _ => check_sound _ _ FieldIncidenceSolution.jointCore_accepted

theorem powers : formerType% Concise.PowerCertificateSemantics.formula_of_accepted :=
  fun n _ _ => check_sound _ _ (PowerCertificateCore.accepted n)

theorem projection : formerType% Concise.ProjectionSolution.formula_of_accepted :=
  fun _ _ => check_sound _ _ ProjectionCoefficientCore.accepted

theorem projector : formerType% Concise.ProjectorCertificateSemantics.formula_of_accepted :=
  fun _ _ => check_sound _ _ ProjectorCertificateCore.accepted

/- The following 30 checks preserve the original statements as propositions.
   No proof of these propositions is asserted. -/
def inspect1 : Prop := formerType% Concise.CompatibleCertificate.distributivity_accepted
def inspect2 : Prop := formerType% Concise.CompatibleCertificate.dual_distributivity_accepted
def inspect3 : Prop := formerType% Concise.ConstructiveCertifiedSoundness.legacy_checked_sound
def inspect4 : Prop := formerType% Concise.ConstructiveCodecs.accepted_exactly
def inspect5 : Prop := formerType% Concise.ConstructiveCodecs.checkTraceProofCode_eq
def inspect15 : Prop := formerType% Concise.ConstructiveCodecs.decodeTraceChildrenFuel_eq
def inspect16 : Prop := formerType% Concise.ConstructiveCodecs.decodeTraceChildren_eq
def inspect17 : Prop := formerType% Concise.ConstructiveCodecs.decodeTraceProofFuel_eq
def inspect18 : Prop := formerType% Concise.ConstructiveCodecs.decodeTraceProof_eq
def inspect19 : Prop := formerType% Concise.ConstructiveWitness.legacy_accepts_encoded
def inspect20 : Prop := formerType% Concise.CubicCertificate.certificateCode_accepted
def inspect21 : Prop := formerType% Concise.CubicCheckerBridge.certificateCode_accepted_from_core
def inspect22 : Prop := formerType% Concise.FieldIncidenceSolution.jointCode_accepted
def inspect23 : Prop := formerType% Concise.IncidenceSolution.jointCode_accepted
def inspect24 : Prop := formerType% Concise.PowerCertificateSemantics.code_accepted
def inspect25 : Prop := formerType% Concise.ProductSolution.code_accepted
def inspect26 : Prop := formerType% Concise.ProductSolution.jointCode_accepted
def inspect27 : Prop := formerType% Concise.ProductSolution.product_of_accepted
def inspect28 : Prop := formerType% Concise.ProjectionSolution.code_accepted
def inspect29 : Prop := formerType% Concise.ProjectorCertificateSemantics.code_accepted
def inspect30 : Prop := formerType% Concise.SignedIncidenceSolution.jointCode_accepted

#print axioms rootBound
#print axioms coordinates
#print axioms firstChild
#print axioms nextChild
#print axioms decrease
#print axioms predecessor
#print axioms decode01
#print axioms decode02
#print axioms decode03
#print axioms decode04
#print axioms decode05
#print axioms decode06
#print axioms decode07
#print axioms decode08
#print axioms decode09
#print axioms decode10
#print axioms decode11
#print axioms decode12
#print axioms decode13
#print axioms decode14
#print axioms decode15
#print axioms decode16
#print axioms decode17
#print axioms decode18
#print axioms decode19
#print axioms decode20
#print axioms decode21
#print axioms decode22
#print axioms decode23
#print axioms decode24
#print axioms decode25
#print axioms decode26
#print axioms decode27
#print axioms decode28
#print axioms decode29
#print axioms decode30
#print axioms decode31
#print axioms decode32

end Concise.DecoderRepair
