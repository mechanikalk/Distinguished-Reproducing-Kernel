import Drk.Papers.Logicality.CheckerClauses

/-! Reversible natural coding of the EXISTING quantified arithmetic formula
syntax. The five tags cover exactly equality, conjunction, disjunction, negation
and existential register binding. Atomic equations retain their existing coding.
This is syntax infrastructure: it supplies no quantified proof rules, accepted
proofs, truth assumptions, diagonal witness or change to the reproductive datum. -/

namespace Drk.Logicality.NativeArithmetic

/-- Five-tag formula coding. Equality's payload is the existing equation code;
bound register indices and the entire body syntax are retained in binder codes. -/
def encodeNFormula : NFormula → ℕ
  | .equal a b => 5 * encodeEquation (a, b)
  | .conj a b => 5 * Nat.pair (encodeNFormula a) (encodeNFormula b) + 1
  | .disj a b => 5 * Nat.pair (encodeNFormula a) (encodeNFormula b) + 2
  | .neg a => 5 * encodeNFormula a + 3
  | .existsReg i body => 5 * Nat.pair i (encodeNFormula body) + 4

/-- The actual recursive decoder. Every recursive subcode is strictly smaller
than its parent; neither a fuel bound nor a well-formedness assumption is added. -/
def decodeNFormula (n : ℕ) : Option NFormula :=
  if n % 5 = 0 then do
    let e ← decodeEquation (n / 5)
    return .equal e.1 e.2
  else if n % 5 = 1 then do
    let a ← decodeNFormula (Nat.unpair (n / 5)).1
    let b ← decodeNFormula (Nat.unpair (n / 5)).2
    return .conj a b
  else if n % 5 = 2 then do
    let a ← decodeNFormula (Nat.unpair (n / 5)).1
    let b ← decodeNFormula (Nat.unpair (n / 5)).2
    return .disj a b
  else if n % 5 = 3 then do
    let a ← decodeNFormula (n / 5)
    return .neg a
  else if n % 5 = 4 then do
    let body ← decodeNFormula (Nat.unpair (n / 5)).2
    return .existsReg (Nat.unpair (n / 5)).1 body
  else none
termination_by n
decreasing_by
  all_goals have hl := Nat.unpair_left_le (n / 5)
  all_goals have hr := Nat.unpair_right_le (n / 5)
  all_goals omega

/-- Decoding recovers the entire original formula, including all binders. -/
-- Review role: MAIN | Logicality.NativeArithmetic.decode_encodeNFormula
theorem decode_encodeNFormula (φ : NFormula) :
    decodeNFormula (encodeNFormula φ) = some φ := by
  induction φ with
  | equal a b =>
    rw [encodeNFormula, decodeNFormula]
    simp [decode_encodeEquation]
  | conj a b ha hb =>
    rw [encodeNFormula, decodeNFormula]
    simp [Nat.add_mod, Nat.mul_add_div, ha, hb]
  | disj a b ha hb =>
    rw [encodeNFormula, decodeNFormula]
    simp [Nat.add_mod, Nat.mul_add_div, ha, hb]
  | neg a ha =>
    rw [encodeNFormula, decodeNFormula]
    simp [Nat.add_mod, Nat.mul_add_div, ha]
  | existsReg i body ih =>
    rw [encodeNFormula, decodeNFormula]
    simp [Nat.add_mod, Nat.mul_add_div, ih]

theorem encodeNFormula_injective : Function.Injective encodeNFormula := by
  intro φ ψ h
  simpa only [decode_encodeNFormula, Option.some.injEq] using congrArg decodeNFormula h

/-- Every raw natural code has formula syntax under these five occupied tags.
This is derived from the actual encoding, not a supplied canonicality premise. -/
theorem encodeNFormula_surjective : Function.Surjective encodeNFormula := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hd := Nat.mod_add_div n 5
    have hm := Nat.mod_lt n (by decide : 0 < 5)
    by_cases h0 : n % 5 = 0
    · obtain ⟨e, he⟩ := encodeEquation_surjective (n / 5)
      refine ⟨.equal e.1 e.2, ?_⟩
      change 5 * encodeEquation e = n
      rw [he]
      omega
    have hdiv : n / 5 < n := by omega
    have hl : (Nat.unpair (n / 5)).1 < n :=
      lt_of_le_of_lt (Nat.unpair_left_le _) hdiv
    have hr : (Nat.unpair (n / 5)).2 < n :=
      lt_of_le_of_lt (Nat.unpair_right_le _) hdiv
    by_cases h1 : n % 5 = 1
    · obtain ⟨a, ha⟩ := ih _ hl
      obtain ⟨b, hb⟩ := ih _ hr
      refine ⟨.conj a b, ?_⟩
      rw [encodeNFormula, ha, hb, Nat.pair_unpair]
      omega
    by_cases h2 : n % 5 = 2
    · obtain ⟨a, ha⟩ := ih _ hl
      obtain ⟨b, hb⟩ := ih _ hr
      refine ⟨.disj a b, ?_⟩
      rw [encodeNFormula, ha, hb, Nat.pair_unpair]
      omega
    by_cases h3 : n % 5 = 3
    · obtain ⟨a, ha⟩ := ih _ hdiv
      refine ⟨.neg a, ?_⟩
      rw [encodeNFormula, ha]
      omega
    · obtain ⟨body, hb⟩ := ih _ hr
      refine ⟨.existsReg (Nat.unpair (n / 5)).1 body, ?_⟩
      rw [encodeNFormula, hb, Nat.pair_unpair]
      omega

/-- The decoder returns a formula on every raw natural input. -/
theorem decodeNFormula_total (n : ℕ) : ∃ φ, decodeNFormula n = some φ := by
  obtain ⟨φ, rfl⟩ := encodeNFormula_surjective n
  exact ⟨φ, decode_encodeNFormula φ⟩

/-- There are no aliases among decoded formula codes. -/
theorem encode_decodeNFormula (n : ℕ) (φ : NFormula)
    (h : decodeNFormula n = some φ) : encodeNFormula φ = n := by
  obtain ⟨ψ, rfl⟩ := encodeNFormula_surjective n
  rw [decode_encodeNFormula, Option.some.injEq] at h
  exact congrArg encodeNFormula h.symm

/-- Exact decoder graph on arbitrary raw codes, with no hidden parsing premise. -/
theorem decodeNFormula_eq_some_iff (n : ℕ) (φ : NFormula) :
    decodeNFormula n = some φ ↔ encodeNFormula φ = n := by
  constructor
  · exact encode_decodeNFormula n φ
  · intro h
    rw [← h]
    exact decode_encodeNFormula φ

end Drk.Logicality.NativeArithmetic
