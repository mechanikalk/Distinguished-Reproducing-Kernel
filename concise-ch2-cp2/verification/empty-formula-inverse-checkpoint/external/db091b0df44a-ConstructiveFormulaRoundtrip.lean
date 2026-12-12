import Concise.ConstructiveFormulaDecoder
import Mathlib.Tactic.Ring

/-! Direct arithmetic facts for the unchanged Nat.pair/Nat.unpair implementation.
The Newton-iteration proof follows the invariant structure of pinned Mathlib
Data/Nat/Sqrt.lean, but does not invoke its sqrt-correctness/pair-inversion
lemmas or their classical proof dependencies. No numeric definition changes. -/
namespace Concise.ConstructiveRoundtrip

theorem pair_left_le (a b : Nat) : a ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs <;> omega

theorem pair_right_le (a b : Nat) : b ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs
  · have h := Nat.le_mul_self b
    omega
  · omega

theorem arithmetic_amgm (a b : Nat) : 4 * a * b ≤ (a + b) * (a + b) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      simpa only [Nat.mul_add, Nat.add_mul, show (4 : Nat) = 1 + 1 + 1 + 1 from rfl,
        Nat.one_mul, Nat.mul_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_le_add_iff_left]
        using Nat.add_le_add_right (ih b) 4

theorem quotient_upper (n g : Nat) (hg : 0 < g) : n < g * (n / g + 1) := by
  calc
    n = g * (n / g) + n % g := (Nat.div_add_mod n g).symm
    _ < g * (n / g) + g := Nat.add_lt_add_left (Nat.mod_lt n hg) _
    _ = g * (n / g + 1) := (Nat.mul_succ _ _).symm

theorem newton_upper (n g : Nat) (hg : 0 < g) :
    n < ((g + n / g) / 2 + 1) * ((g + n / g) / 2 + 1) := by
  let m := (g + n / g) / 2
  have hhalf : g + n / g + 1 ≤ 2 * (m + 1) := by dsimp [m]; omega
  have hsum : g * g + n < 2 * g * (m + 1) := by
    calc
      g * g + n < g * g + g * (n / g + 1) := Nat.add_lt_add_left (quotient_upper n g hg) _
      _ = g * (g + n / g + 1) := by ring
      _ ≤ g * (2 * (m + 1)) := Nat.mul_le_mul_left g hhalf
      _ = 2 * g * (m + 1) := by ring
  have hproduct : (4 * (g * g)) * n < (4 * (g * g)) * ((m + 1) * (m + 1)) := by
    calc
      _ ≤ (g * g + n) * (g * g + n) := arithmetic_amgm (g * g) n
      _ < (2 * g * (m + 1)) * (2 * g * (m + 1)) := Nat.mul_self_lt_mul_self hsum
      _ = _ := by ring
  apply Nat.lt_of_not_ge
  intro hbad
  exact Nat.not_le_of_gt hproduct (Nat.mul_le_mul_left _ hbad)

theorem sqrt_iter_lower (n g : Nat) : Nat.sqrt.iter n g * Nat.sqrt.iter n g ≤ n := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    rw [Nat.sqrt.iter]
    split_ifs with hnext
    · exact ih _ hnext
    · have hdiv : g ≤ n / g := by omega
      exact Nat.mul_le_of_le_div _ _ _ hdiv

theorem sqrt_iter_upper (n g : Nat) (hupper : n < (g + 1) * (g + 1)) :
    n < (Nat.sqrt.iter n g + 1) * (Nat.sqrt.iter n g + 1) := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    rw [Nat.sqrt.iter]
    split_ifs with hnext
    · have hg : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) hnext
      exact ih _ hnext (newton_upper n g hg)
    · exact hupper

theorem initial_sqrt_guess_upper (n : Nat) :
    n < ((1 <<< (n.log2 / 2 + 1)) + 1) * ((1 <<< (n.log2 / 2 + 1)) + 1) := by
  have he : n.log2 + 1 ≤ (n.log2 / 2 + 1) + (n.log2 / 2 + 1) := by omega
  have hp : 2 ^ (n.log2 + 1) ≤ 2 ^ ((n.log2 / 2 + 1) + (n.log2 / 2 + 1)) :=
    Nat.pow_le_pow_right (by decide) he
  have hn : n < 2 ^ (n.log2 / 2 + 1) * 2 ^ (n.log2 / 2 + 1) := by
    simpa only [Nat.pow_add] using Nat.lt_of_lt_of_le Nat.lt_log2_self hp
  rw [Nat.one_shiftLeft]
  exact Nat.lt_of_lt_of_le hn (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))

theorem sqrt_lower (n : Nat) : Nat.sqrt n * Nat.sqrt n ≤ n := by
  rw [Nat.sqrt]
  split_ifs with hn
  · have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl <;> decide
  · exact sqrt_iter_lower _ _

theorem sqrt_upper (n : Nat) : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
  rw [Nat.sqrt]
  split_ifs with hn
  · have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl <;> decide
  · exact sqrt_iter_upper _ _ (initial_sqrt_guess_upper n)

theorem sqrt_unique (n q : Nat) (hlo : q * q ≤ n) (hhi : n < (q + 1) * (q + 1)) :
    Nat.sqrt n = q := by
  have hsl := sqrt_lower n
  have hsu := sqrt_upper n
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    have hm := Nat.mul_self_le_mul_self (show q + 1 ≤ Nat.sqrt n by omega)
    omega
  · apply Nat.le_of_not_gt
    intro h
    have hm := Nat.mul_self_le_mul_self (show Nat.sqrt n + 1 ≤ q by omega)
    omega

theorem sqrt_square_band (q a : Nat) (ha : a ≤ q + q) :
    Nat.sqrt (q * q + a) = q := by
  apply sqrt_unique
  · omega
  · have he : (q + 1) * (q + 1) = q * q + q + q + 1 := by ring
    rw [he]
    omega

theorem unpair_pair (a b : Nat) : Nat.unpair (Nat.pair a b) = (a, b) := by
  unfold Nat.pair
  split_ifs with h
  · have hs := sqrt_square_band b a (by omega)
    simp only [Nat.unpair, hs, Nat.add_sub_cancel_left, if_pos h]
  · have hs : Nat.sqrt (a * a + a + b) = a := by
      rw [Nat.add_assoc]
      exact sqrt_square_band a (a + b) (by omega)
    unfold Nat.unpair
    rw [hs]
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
    rw [if_neg (by omega : ¬ a + b < a)]

end Concise.ConstructiveRoundtrip


/-! Direct round trips for the existing native arithmetic/formula syntax and
unchanged numerical encoding. The structural decoders are proved correct on
encoded data directly, without inherited logical decoders or compatibility.
Fuel bounds are internal; the three public wrappers have no extra premise. -/
namespace Concise.ConstructiveRoundtrip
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

end Concise.ConstructiveRoundtrip
