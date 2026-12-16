import PairingRoundtripDraft

/-! Direct round trips for the existing native arithmetic/formula syntax and
unchanged numerical encoding. The structural decoders are proved correct on
encoded data directly, without inherited logical decoders or compatibility.
Fuel bounds are internal; the three public wrappers have no extra premise. -/
namespace Concise.ConstructiveRoundtripDraft
open Drk.Logicality.NativeArithmetic

theorem tagged_div (k n r : Nat) (hk : 0 < k) (hr : r < k) :
    (k * n + r) / k = n := by
  rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero]

theorem tagged_mod (k n r : Nat) (hr : r < k) :
    (k * n + r) % k = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem decodeATermFuel_encode (a : ATerm) (fuel : Nat) (h : encodeATerm a < fuel) :
    Concise.ConstructiveCodecs.decodeATermFuel fuel (encodeATerm a) = some a := by
  induction a generalizing fuel with
  | lit n =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      change Concise.ConstructiveCodecs.decodeATermFuel (fuel + 1) (4 * n + 0) = some (.lit n)
      rw [Concise.ConstructiveCodecs.decodeATermFuel, tagged_mod 4 n 0 (by decide), if_pos rfl,
        tagged_div 4 n 0 (by decide) (by decide)]
  | ref i =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [encodeATerm, Concise.ConstructiveCodecs.decodeATermFuel, tagged_mod 4 i 1 (by decide),
        if_neg (by decide), if_pos rfl, tagged_div 4 i 1 (by decide) (by decide)]
  | plus a b ha hb =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hl : encodeATerm a < fuel := by
        have := pair_left_le (encodeATerm a) (encodeATerm b)
        change 4 * Nat.pair (encodeATerm a) (encodeATerm b) + 2 < fuel + 1 at h
        omega
      have hr : encodeATerm b < fuel := by
        have := pair_right_le (encodeATerm a) (encodeATerm b)
        change 4 * Nat.pair (encodeATerm a) (encodeATerm b) + 2 < fuel + 1 at h
        omega
      rw [encodeATerm, Concise.ConstructiveCodecs.decodeATermFuel, tagged_mod 4 _ 2 (by decide),
        if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 4 _ 2 (by decide) (by decide), unpair_pair, ha fuel hl]
      change (Concise.ConstructiveCodecs.decodeATermFuel fuel (encodeATerm b)).bind (fun b => some (ATerm.plus a b)) = some (ATerm.plus a b)
      rw [hb fuel hr]
      rfl
  | times a b ha hb =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hl : encodeATerm a < fuel := by
        have := pair_left_le (encodeATerm a) (encodeATerm b)
        change 4 * Nat.pair (encodeATerm a) (encodeATerm b) + 3 < fuel + 1 at h
        omega
      have hr : encodeATerm b < fuel := by
        have := pair_right_le (encodeATerm a) (encodeATerm b)
        change 4 * Nat.pair (encodeATerm a) (encodeATerm b) + 3 < fuel + 1 at h
        omega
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
    | zero => omega
    | succ fuel =>
      change Concise.ConstructiveCodecs.decodeNFormulaFuel (fuel + 1) (5 * encodeEquation (a,b) + 0) = some (.equal a b)
      rw [Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 0 (by decide), if_pos rfl,
        tagged_div 5 _ 0 (by decide) (by decide), decodeEquation_encode]
      rfl
  | conj a b ha hb =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hl : encodeNFormula a < fuel := by
        have := pair_left_le (encodeNFormula a) (encodeNFormula b)
        change 5 * Nat.pair (encodeNFormula a) (encodeNFormula b) + 1 < fuel + 1 at h
        omega
      have hr : encodeNFormula b < fuel := by
        have := pair_right_le (encodeNFormula a) (encodeNFormula b)
        change 5 * Nat.pair (encodeNFormula a) (encodeNFormula b) + 1 < fuel + 1 at h
        omega
      rw [encodeNFormula, Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 1 (by decide),
        if_neg (by decide), if_pos rfl,
        tagged_div 5 _ 1 (by decide) (by decide), unpair_pair, ha fuel hl]
      change (Concise.ConstructiveCodecs.decodeNFormulaFuel fuel (encodeNFormula b)).bind (fun b => some (NFormula.conj a b)) = some (NFormula.conj a b)
      rw [hb fuel hr]
      rfl
  | disj a b ha hb =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hl : encodeNFormula a < fuel := by
        have := pair_left_le (encodeNFormula a) (encodeNFormula b)
        change 5 * Nat.pair (encodeNFormula a) (encodeNFormula b) + 2 < fuel + 1 at h
        omega
      have hr : encodeNFormula b < fuel := by
        have := pair_right_le (encodeNFormula a) (encodeNFormula b)
        change 5 * Nat.pair (encodeNFormula a) (encodeNFormula b) + 2 < fuel + 1 at h
        omega
      rw [encodeNFormula, Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 2 (by decide),
        if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 5 _ 2 (by decide) (by decide), unpair_pair, ha fuel hl]
      change (Concise.ConstructiveCodecs.decodeNFormulaFuel fuel (encodeNFormula b)).bind (fun b => some (NFormula.disj a b)) = some (NFormula.disj a b)
      rw [hb fuel hr]
      rfl
  | neg a ha =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hl : encodeNFormula a < fuel := by
        change 5 * encodeNFormula a + 3 < fuel + 1 at h
        omega
      rw [encodeNFormula, Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 3 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 5 _ 3 (by decide) (by decide), ha fuel hl]
      rfl
  | existsReg i body ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hr : encodeNFormula body < fuel := by
        have := pair_right_le i (encodeNFormula body)
        change 5 * Nat.pair i (encodeNFormula body) + 4 < fuel + 1 at h
        omega
      rw [encodeNFormula, Concise.ConstructiveCodecs.decodeNFormulaFuel, tagged_mod 5 _ 4 (by decide),
        if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
        tagged_div 5 _ 4 (by decide) (by decide), unpair_pair, ih fuel hr]
      rfl

/-- Full original formula syntax, including arbitrary registers and binders;
no fuel, closedness, generated-proof or semantic-truth premise. -/
theorem decodeNFormula_encode (φ : NFormula) :
    Concise.ConstructiveCodecs.decodeNFormula (encodeNFormula φ) = some φ :=
  decodeNFormulaFuel_encode φ _ (Nat.lt_succ_self _)

end Concise.ConstructiveRoundtripDraft
