import PairingInverse
import Concise.ConstructiveFormulaDecoder

/-! Direct round trips for the existing native arithmetic/formula syntax and
unchanged numerical encoding. The structural decoders are proved correct on
encoded data directly, without inherited logical decoders or compatibility.
Fuel bounds are internal; the three public wrappers have no extra premise. -/
namespace Concise.RoundtripReductionDraft
open Drk.Logicality.NativeArithmetic

theorem decodeATermFuel_encode (a : ATerm) (fuel : Nat) (h : encodeATerm a < fuel) :
    Concise.ConstructiveCodecs.decodeATermFuel fuel (encodeATerm a) = some a := by
  induction a generalizing fuel with
  | lit n =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      change Concise.ConstructiveCodecs.decodeATermFuel (fuel + 1) (4 * n + 0) = some (.lit n)
      rw [Concise.ConstructiveCodecs.decodeATermFuel, tagged_mod 4 n 0 (by decide), if_pos rfl,
        tagged_div 4 n 0 (by decide) (by decide)]
  | ref i =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      rw [encodeATerm, Concise.ConstructiveCodecs.decodeATermFuel, tagged_mod 4 i 1 (by decide),
        if_neg (by decide), if_pos rfl, tagged_div 4 i 1 (by decide) (by decide)]
  | plus a b ha hb =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hl : encodeATerm a < fuel :=
        code_child_lt (pair_left_le (encodeATerm a) (encodeATerm b)) (by decide : 0<4) (by decide : 0<2) h
      have hr : encodeATerm b < fuel :=
        code_child_lt (pair_right_le (encodeATerm a) (encodeATerm b)) (by decide : 0<4) (by decide : 0<2) h
      rw [encodeATerm, Concise.ConstructiveCodecs.decodeATermFuel, tagged_mod 4 _ 2 (by decide),
        if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 4 _ 2 (by decide) (by decide), unpair_pair, ha fuel hl]
      change (Concise.ConstructiveCodecs.decodeATermFuel fuel (encodeATerm b)).bind (fun b => some (ATerm.plus a b)) = some (ATerm.plus a b)
      rw [hb fuel hr]
      rfl
  | times a b ha hb =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hl : encodeATerm a < fuel :=
        code_child_lt (pair_left_le (encodeATerm a) (encodeATerm b)) (by decide : 0<4) (by decide : 0<3) h
      have hr : encodeATerm b < fuel :=
        code_child_lt (pair_right_le (encodeATerm a) (encodeATerm b)) (by decide : 0<4) (by decide : 0<3) h
      rw [encodeATerm, Concise.ConstructiveCodecs.decodeATermFuel, tagged_mod 4 _ 3 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 4 _ 3 (by decide) (by decide), unpair_pair, ha fuel hl]
      change (Concise.ConstructiveCodecs.decodeATermFuel fuel (encodeATerm b)).bind (fun b => some (ATerm.times a b)) = some (ATerm.times a b)
      rw [hb fuel hr]
      rfl

theorem decodeATerm_encode (a : ATerm) : Concise.ConstructiveCodecs.decodeATerm (encodeATerm a) = some a :=
  decodeATermFuel_encode a _ (Nat.lt_succ_self _)

theorem decodeEquation_encode (e : Equation) : Concise.ConstructiveCodecs.decodeEquation (encodeEquation e) = some e := by
  rw [Concise.ConstructiveCodecs.decodeEquation, encodeEquation, unpair_pair, decodeATerm_encode]
  change (Concise.ConstructiveCodecs.decodeATerm (encodeATerm e.2)).bind _ = some e
  rw [decodeATerm_encode]
  rfl

theorem decodeNFormulaFuel_encode (φ : NFormula) (fuel : Nat) (h : encodeNFormula φ < fuel) :
    Concise.ConstructiveCodecs.decodeNFormulaFuel fuel (encodeNFormula φ) = some φ := by
  induction φ generalizing fuel with
  | equal a b =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      change Concise.ConstructiveCodecs.decodeNFormulaFuel (fuel + 1) (5 * encodeEquation (a,b) + 0) = some (.equal a b)
      rw [Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 0 (by decide), if_pos rfl,
        tagged_div 5 _ 0 (by decide) (by decide), decodeEquation_encode]
      rfl
  | conj a b ha hb =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hl : encodeNFormula a < fuel :=
        code_child_lt (pair_left_le (encodeNFormula a) (encodeNFormula b)) (by decide : 0<5) (by decide : 0<1) h
      have hr : encodeNFormula b < fuel :=
        code_child_lt (pair_right_le (encodeNFormula a) (encodeNFormula b)) (by decide : 0<5) (by decide : 0<1) h
      rw [encodeNFormula, Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 1 (by decide),
        if_neg (by decide), if_pos rfl,
        tagged_div 5 _ 1 (by decide) (by decide), unpair_pair, ha fuel hl]
      change (Concise.ConstructiveCodecs.decodeNFormulaFuel fuel (encodeNFormula b)).bind (fun b => some (NFormula.conj a b)) = some (NFormula.conj a b)
      rw [hb fuel hr]
      rfl
  | disj a b ha hb =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hl : encodeNFormula a < fuel :=
        code_child_lt (pair_left_le (encodeNFormula a) (encodeNFormula b)) (by decide : 0<5) (by decide : 0<2) h
      have hr : encodeNFormula b < fuel :=
        code_child_lt (pair_right_le (encodeNFormula a) (encodeNFormula b)) (by decide : 0<5) (by decide : 0<2) h
      rw [encodeNFormula, Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 2 (by decide),
        if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 5 _ 2 (by decide) (by decide), unpair_pair, ha fuel hl]
      change (Concise.ConstructiveCodecs.decodeNFormulaFuel fuel (encodeNFormula b)).bind (fun b => some (NFormula.disj a b)) = some (NFormula.disj a b)
      rw [hb fuel hr]
      rfl
  | neg a ha =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hl : encodeNFormula a < fuel :=
        code_child_lt (Nat.le_refl _) (by decide : 0<5) (by decide : 0<3) h
      rw [encodeNFormula, Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 3 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 5 _ 3 (by decide) (by decide), ha fuel hl]
      rfl
  | existsReg i body ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have hr : encodeNFormula body < fuel :=
        code_child_lt (pair_right_le i (encodeNFormula body)) (by decide : 0<5) (by decide : 0<4) h
      rw [encodeNFormula, Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 4 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 5 _ 4 (by decide) (by decide), unpair_pair, ih fuel hr]
      rfl

/-- Full original formula syntax, including arbitrary registers and binders;
no fuel, closedness, generated-proof or semantic-truth premise. -/
theorem decodeNFormula_encode (φ : NFormula) :
    Concise.ConstructiveCodecs.decodeNFormula (encodeNFormula φ) = some φ :=
  decodeNFormulaFuel_encode φ _ (Nat.lt_succ_self _)

end Concise.RoundtripReductionDraft
