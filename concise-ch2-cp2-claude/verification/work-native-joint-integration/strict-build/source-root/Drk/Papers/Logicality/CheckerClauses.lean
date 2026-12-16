import Drk.Papers.Logicality.ArithmeticRelations

/-! Exact arithmetic reflection of the reflexivity clause of the current raw-code
proof checker. This closes one actual checker clause on all raw inputs, including
wrong conclusions. The formula uses no checking/decoding predicate atom. It is
NOT the uniform recursive proof predicate required for Godel diagonalization. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- All four term tags are occupied; every natural code has a unique term.
This fact is derived for the existing encoding rather than assumed as canonicality. -/
theorem encodeATerm_surjective : Function.Surjective encodeATerm := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hd := Nat.mod_add_div n 4
    by_cases h0 : n % 4 = 0
    · exact ⟨.lit (n / 4), by simp only [encodeATerm]; omega⟩
    by_cases h1 : n % 4 = 1
    · exact ⟨.ref (n / 4), by simp only [encodeATerm]; omega⟩
    have hl : (Nat.unpair (n / 4)).1 < n := by
      have := Nat.unpair_left_le (n / 4); omega
    have hr : (Nat.unpair (n / 4)).2 < n := by
      have := Nat.unpair_right_le (n / 4); omega
    obtain ⟨a, ha⟩ := ih _ hl
    obtain ⟨b, hb⟩ := ih _ hr
    by_cases h2 : n % 4 = 2
    · refine ⟨.plus a b, ?_⟩
      rw [encodeATerm, ha, hb, Nat.pair_unpair]
      omega
    · refine ⟨.times a b, ?_⟩
      rw [encodeATerm, ha, hb, Nat.pair_unpair]
      omega

theorem decodeATerm_total (n : ℕ) : ∃ a, decodeATerm n = some a := by
  obtain ⟨a, rfl⟩ := encodeATerm_surjective n
  exact ⟨a, decode_encodeATerm a⟩

theorem encode_decodeATerm (n : ℕ) (a : ATerm) (h : decodeATerm n = some a) :
    encodeATerm a = n := by
  obtain ⟨b, rfl⟩ := encodeATerm_surjective n
  rw [decode_encodeATerm, Option.some.injEq] at h
  exact congrArg encodeATerm h.symm

theorem encodeEquation_surjective : Function.Surjective encodeEquation := by
  intro n
  obtain ⟨a, ha⟩ := encodeATerm_surjective (Nat.unpair n).1
  obtain ⟨b, hb⟩ := encodeATerm_surjective (Nat.unpair n).2
  exact ⟨(a, b), by simp [encodeEquation, ha, hb]⟩

theorem encode_decodeEquation (n : ℕ) (e : Equation) (h : decodeEquation n = some e) :
    encodeEquation e = n := by
  obtain ⟨f, rfl⟩ := encodeEquation_surjective n
  rw [decode_encodeEquation, Option.some.injEq] at h
  exact congrArg encodeEquation h.symm

/-- Registers 0 and 1 contain the actual proof and conclusion codes. Register 2
is bound to the term code; no extra term-well-formedness premise is necessary. -/
def reflexivityFormula : NFormula :=
  .existsReg 2 (.conj (.equal (.ref 0) (.times (.lit 8) (.ref 2)))
    (pairFormula (.ref 2) (.ref 2) (.ref 1)))

theorem number_reflexivityFormula (ρ : ℕ → ℕ) :
    numberFormula ρ reflexivityFormula ↔
      ∃ a, ρ 0 = encodeAProof (.refl a) ∧ ρ 1 = encodeEquation (a, a) := by
  simp only [reflexivityFormula, numberFormula, number_pairFormula, evalNumber]
  simp only [Function.update_apply, show (0 : ℕ) ≠ 2 by decide,
    show (1 : ℕ) ≠ 2 by decide, if_false, if_true]
  constructor
  · rintro ⟨n, hp, he⟩
    obtain ⟨a, rfl⟩ := encodeATerm_surjective n
    exact ⟨a, hp, he⟩
  · rintro ⟨a, hp, he⟩
    exact ⟨encodeATerm a, hp, he⟩

/-- Exact raw-code checker acceptance for its reflexivity branch, including
rejection of a mismatched conclusion code. No soundness assumption is used. -/
theorem reflexivityFormula_iff_check (ρ : ℕ → ℕ) :
    numberFormula ρ reflexivityFormula ↔
      checkArithmeticProof (ρ 0) (ρ 1) = true ∧ ρ 0 % 8 = 0 := by
  rw [number_reflexivityFormula]
  constructor
  · rintro ⟨a, hp, he⟩
    rw [hp, he, checkArithmeticProof_encode]
    exact ⟨rfl, by simp [encodeAProof]⟩
  · rintro ⟨hc, ht⟩
    obtain ⟨p, e, hp, he, hi⟩ := (checkArithmeticProof_iff (ρ 0) (ρ 1)).1 hc
    rw [decodeAProof] at hp
    simp only [ht, ↓reduceIte] at hp
    obtain ⟨a, ha⟩ := decodeATerm_total (ρ 0 / 8)
    simp [ha] at hp
    subst p
    have heq : e = (a, a) := by simpa only [inferAProof, Option.some.injEq] using hi.symm
    subst e
    refine ⟨a, ?_, (encode_decodeEquation (ρ 1) (a, a) he).symm⟩
    have hcanon := encode_decodeATerm (ρ 0 / 8) a ha
    simp only [encodeAProof, hcanon]
    omega

noncomputable section

-- Review role: MAIN | Logicality.NativeArithmetic.native_reflexivity_iff_check
theorem native_reflexivity_iff_check {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) reflexivityFormula ↔
      checkArithmeticProof (ρ 0) (ρ 1) = true ∧ ρ 0 % 8 = 0 :=
  (nativeFormula_prepare s ρ _).trans (reflexivityFormula_iff_check ρ)

/-- A native reflexivity graph supplies an accepted raw-code proof and therefore
the already-proved FULL reproductive arithmetic witness. -/
theorem native_reflexivity_witness {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ)
    (h : NativeFormula (prepareRegisters s ρ) reflexivityFormula) :
    ∃ p e, decodeAProof (ρ 0) = some p ∧ decodeEquation (ρ 1) = some e ∧
      (arithmeticDatum compact).Event (arithmeticPacket s e p)
        (arithmeticPacket ((datum compact).successor s) e p) ∧
      (arithmeticPacket s e p).content (.inr 4) = 0 :=
  checkedCode_reproductiveWitness s hs (ρ 0) (ρ 1)
    ((native_reflexivity_iff_check s ρ).1 h).1

end
end Drk.Logicality.NativeArithmetic
