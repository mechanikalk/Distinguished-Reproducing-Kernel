import Drk.Papers.Logicality.NativeQuantifiers

/-! Arithmetic formulas for the concrete code infrastructure already used by
Logicality. Formulas contain only native equality, addition, multiplication,
logical connectives and native numeral quantifiers. Pairing, quotient/remainder,
and numerical proof instantiation are EXPANDED formulas, never new atoms.
These are exact graph-interpretation theorems. Uniform representation of a
recursive proof checker/substitution trace and derivability of those graphs in
an internal quantified calculus remain separate obligations. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- A fresh bound-register index can be computed from finite term syntax. -/
def referenceBound : ATerm → ℕ
  | .lit _ => 0
  | .ref i => i + 1
  | .plus a b => max (referenceBound a) (referenceBound b)
  | .times a b => max (referenceBound a) (referenceBound b)

theorem evalNumber_update_fresh (ρ : ℕ → ℕ) (a : ATerm) (i n : ℕ)
    (hi : referenceBound a ≤ i) :
    evalNumber (Function.update ρ i n) a = evalNumber ρ a := by
  induction a with
  | lit k => rfl
  | ref j =>
    have hj : j ≠ i := by simp only [referenceBound] at hi; omega
    simp only [evalNumber, Function.update_of_ne hj]
  | plus a b ha hb | times a b ha hb =>
    have hh := max_le_iff.mp hi
    simp only [evalNumber, ha hh.1, hb hh.2]

/-- Strict order as addition of a generated numeral plus one. -/
def lessFormula (a b : ATerm) : NFormula :=
  let k := max (referenceBound a) (referenceBound b)
  .existsReg k (.equal (.plus (.plus a (.ref k)) (.lit 1)) b)

theorem number_lessFormula (ρ : ℕ → ℕ) (a b : ATerm) :
    numberFormula ρ (lessFormula a b) ↔ evalNumber ρ a < evalNumber ρ b := by
  have ha := le_max_left (referenceBound a) (referenceBound b)
  have hb := le_max_right (referenceBound a) (referenceBound b)
  simp only [lessFormula, numberFormula, evalNumber,
    evalNumber_update_fresh ρ a _ _ ha, evalNumber_update_fresh ρ b _ _ hb,
    Function.update_self]
  constructor
  · rintro ⟨n, hn⟩; omega
  · intro h; exact ⟨evalNumber ρ b - evalNumber ρ a - 1, by omega⟩

/-- The exact polynomial branches of the EXISTING Nat.pair coding function. -/
def pairFormula (a b z : ATerm) : NFormula :=
  .disj
    (.conj (lessFormula a b) (.equal z (.plus (.times b b) a)))
    (.conj (.neg (lessFormula a b)) (.equal z (.plus (.plus (.times a a) a) b)))

theorem number_pairFormula (ρ : ℕ → ℕ) (a b z : ATerm) :
    numberFormula ρ (pairFormula a b z) ↔
      evalNumber ρ z = Nat.pair (evalNumber ρ a) (evalNumber ρ b) := by
  simp only [pairFormula, numberFormula, number_lessFormula, evalNumber, Nat.pair]
  split_ifs with h <;> simp [h]

/-- Division is represented by its arithmetic equation and the strict remainder
bound, rather than by a division or decoder atom. -/
def quotientRemainderFormula (n d q r : ATerm) : NFormula :=
  .conj (.equal n (.plus (.times d q) r)) (lessFormula r d)

theorem number_quotientRemainderFormula (ρ : ℕ → ℕ) (n d q r : ATerm) :
    numberFormula ρ (quotientRemainderFormula n d q r) ↔
      0 < evalNumber ρ d ∧ evalNumber ρ q = evalNumber ρ n / evalNumber ρ d ∧
        evalNumber ρ r = evalNumber ρ n % evalNumber ρ d := by
  simp only [quotientRemainderFormula, numberFormula, number_lessFormula, evalNumber]
  constructor
  · rintro ⟨he, hl⟩
    refine ⟨by omega, ?_, ?_⟩
    · rw [he, Nat.mul_add_div (by omega : 0 < evalNumber ρ d), Nat.div_eq_of_lt hl, add_zero]
    · rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
  · rintro ⟨hd, hq, hr⟩
    rw [hq, hr]
    exact ⟨(Nat.div_add_mod (evalNumber ρ n) (evalNumber ρ d)).symm,
      Nat.mod_lt _ hd⟩

/-- Registers 0,1,2,3 are substitution index, input proof code, numeral and
output proof code. Registers 4 and 5 are locally bound intermediate values. -/
def numericalProofFormula : NFormula :=
  .existsReg 4 (.existsReg 5
    (.conj (pairFormula (.times (.lit 4) (.ref 2)) (.ref 1) (.ref 4))
      (.conj (pairFormula (.ref 0) (.ref 4) (.ref 5))
        (.equal (.ref 3) (.plus (.times (.lit 8) (.ref 5)) (.lit 6))))))

/-- The formula represents the existing transformation on RAW proof codes,
including noncanonical/invalid input codes; validity is a separate check. -/
theorem number_numericalProofFormula (ρ : ℕ → ℕ) :
    numberFormula ρ numericalProofFormula ↔
      ρ 3 = numericalProofCode (ρ 0) (ρ 1) (ρ 2) := by
  simp only [numericalProofFormula, numberFormula, number_pairFormula, evalNumber]
  simp only [Function.update_apply, show (0 : ℕ) ≠ 5 by decide,
    show (0 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 5 by decide,
    show (1 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 5 by decide,
    show (2 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 5 by decide,
    show (3 : ℕ) ≠ 4 by decide, show (4 : ℕ) ≠ 5 by decide,
    if_false, if_true]
  simp [numericalProofCode]

/-- The literal/reference cases of numerical TERM substitution, as one uniform
formula on raw codes. Recursive binary cases will need a finite trace graph. -/
def leafSubstitutionFormula : NFormula :=
  .existsReg 4 (.disj
    (.conj (.equal (.ref 2) (.times (.lit 4) (.ref 4)))
      (.equal (.ref 3) (.ref 2)))
    (.conj (.equal (.ref 2) (.plus (.times (.lit 4) (.ref 4)) (.lit 1)))
      (.disj
        (.conj (.equal (.ref 4) (.ref 0))
          (.equal (.ref 3) (.times (.lit 4) (.ref 1))))
        (.conj (.neg (.equal (.ref 4) (.ref 0))) (.equal (.ref 3) (.ref 2))))))

theorem number_leafSubstitutionFormula (ρ : ℕ → ℕ) :
    numberFormula ρ leafSubstitutionFormula ↔
      (∃ k, ρ 2 = encodeATerm (.lit k) ∧
        ρ 3 = encodeATerm (substituteA (ρ 0) (.lit (ρ 1)) (.lit k))) ∨
      (∃ k, ρ 2 = encodeATerm (.ref k) ∧
        ρ 3 = encodeATerm (substituteA (ρ 0) (.lit (ρ 1)) (.ref k))) := by
  simp only [leafSubstitutionFormula, numberFormula, evalNumber]
  simp only [Function.update_apply, show (0 : ℕ) ≠ 4 by decide,
    show (1 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 4 by decide,
    show (3 : ℕ) ≠ 4 by decide, if_false, if_true, exists_or]
  apply or_congr
  · apply exists_congr
    intro k
    simp only [encodeATerm, substituteA]
    constructor
    · rintro ⟨hi, ho⟩; exact ⟨hi, ho.trans hi⟩
    · rintro ⟨hi, ho⟩; exact ⟨hi, ho.trans hi.symm⟩
  · apply exists_congr
    intro k
    by_cases hk : k = ρ 0
    · simp [encodeATerm, substituteA, hk]
    · simp only [encodeATerm, substituteA, hk, if_false, false_and, not_false_eq_true, true_and, false_or]
      constructor
      · rintro ⟨hi, ho⟩; exact ⟨hi, ho.trans hi⟩
      · rintro ⟨hi, ho⟩; exact ⟨hi, ho.trans hi.symm⟩

noncomputable section

/-- Native graph correctness for the pairing function used by every existing
term/equation/proof encoding, on complete states retaining arbitrary source content. -/
theorem native_pairFormula {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ)
    (a b z : ATerm) :
    NativeFormula (prepareRegisters s ρ) (pairFormula a b z) ↔
      evalNumber ρ z = Nat.pair (evalNumber ρ a) (evalNumber ρ b) :=
  (nativeFormula_prepare s ρ _).trans (number_pairFormula ρ a b z)

theorem native_quotientRemainderFormula {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (n d q r : ATerm) :
    NativeFormula (prepareRegisters s ρ) (quotientRemainderFormula n d q r) ↔
      0 < evalNumber ρ d ∧ evalNumber ρ q = evalNumber ρ n / evalNumber ρ d ∧
        evalNumber ρ r = evalNumber ρ n % evalNumber ρ d :=
  (nativeFormula_prepare s ρ _).trans (number_quotientRemainderFormula ρ n d q r)

-- Review role: MAIN | Logicality.NativeArithmetic.native_numericalProofFormula
theorem native_numericalProofFormula {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) numericalProofFormula ↔
      ρ 3 = numericalProofCode (ρ 0) (ρ 1) (ρ 2) :=
  (nativeFormula_prepare s ρ _).trans (number_numericalProofFormula ρ)

theorem native_leafSubstitutionFormula {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) leafSubstitutionFormula ↔
      (∃ k, ρ 2 = encodeATerm (.lit k) ∧
        ρ 3 = encodeATerm (substituteA (ρ 0) (.lit (ρ 1)) (.lit k))) ∨
      (∃ k, ρ 2 = encodeATerm (.ref k) ∧
        ρ 3 = encodeATerm (substituteA (ρ 0) (.lit (ρ 1)) (.ref k))) :=
  (nativeFormula_prepare s ρ _).trans (number_leafSubstitutionFormula ρ)

/-- A proof code satisfying the native instantiation formula preserves the
existing checker acceptance, together with actual equation-code substitution. -/
theorem native_numericalProof_preserves_check {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (eCode : ℕ)
    (hgraph : NativeFormula (prepareRegisters s ρ) numericalProofFormula)
    (hcheck : checkArithmeticProof (ρ 1) eCode = true) :
    ∃ outCode, numericalSubstitutionCode (ρ 0) eCode (ρ 2) = some outCode ∧
      checkArithmeticProof (ρ 3) outCode = true := by
  rw [(native_numericalProofFormula s ρ).1 hgraph]
  exact checked_numericalCodes (ρ 0) (ρ 2) (ρ 1) eCode hcheck

end
end Drk.Logicality.NativeArithmetic
