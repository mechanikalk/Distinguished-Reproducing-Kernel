import Drk.Papers.Logicality.FormulaCoding

/-! Numeral binding and semantic diagonalization for the existing quantified
formula syntax. The wrapper binds a specified register to a literal and preserves
the original body's binder scopes. Its code graph is expanded arithmetically.
The final equivalence states BOTH environment updates for an arbitrary target;
no closedness, internal derivability, unprovability or authority result is claimed.
No atomic-only proof checker is substituted for a quantified proof calculus. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- A numeral-binding wrapper. Inner binders in the original body retain their
ordinary scope, including shadowing of the selected register. -/
def bindNumeral (i n : ℕ) (φ : NFormula) : NFormula :=
  .existsReg i (.conj (.equal (.ref i) (.lit n)) φ)

theorem number_bindNumeral (ρ : ℕ → ℕ) (i n : ℕ) (φ : NFormula) :
    numberFormula ρ (bindNumeral i n φ) ↔
      numberFormula (Function.update ρ i n) φ := by
  simp [bindNumeral, numberFormula, evalNumber]

/-- Register-zero specialization used by the diagonal construction. This is
semantic numeral substitution by binding, not a recursive syntax rewrite. -/
def substZeroFormula (n : ℕ) (φ : NFormula) : NFormula := bindNumeral 0 n φ

theorem number_substZeroFormula (ρ : ℕ → ℕ) (n : ℕ) (φ : NFormula) :
    numberFormula ρ (substZeroFormula n φ) ↔
      numberFormula (Function.update ρ 0 n) φ :=
  number_bindNumeral ρ 0 n φ

/-- Exact code of the fixed binding prefix, using the existing Nat.pair coding.
Nat.pair is represented by its already-proved piecewise arithmetic formula. -/
def diagCode (n c : ℕ) : ℕ :=
  let equalityCode := 5 * Nat.pair 1 (4 * n)
  let conjunctionCode := 5 * Nat.pair equalityCode c + 1
  5 * Nat.pair 0 conjunctionCode + 4

theorem encode_substZeroFormula (n : ℕ) (φ : NFormula) :
    encodeNFormula (substZeroFormula n φ) = diagCode n (encodeNFormula φ) := rfl

/-- The diagonal transformation feeds the original formula code into its own
register-zero binding prefix. It does not assert any truth or provability fact. -/
def selfDiagCode (c : ℕ) : ℕ := diagCode c c

theorem encode_selfSubstZeroFormula (φ : NFormula) :
    encodeNFormula (substZeroFormula (encodeNFormula φ) φ) =
      selfDiagCode (encodeNFormula φ) := rfl

theorem decode_diagCode (n : ℕ) (φ : NFormula) :
    decodeNFormula (diagCode n (encodeNFormula φ)) = some (substZeroFormula n φ) := by
  rw [← encode_substZeroFormula]
  exact decode_encodeNFormula _

/-- All raw formula codes are covered by the existing total coding theorem.
The graph's output decodes to the actual bound formula, without an extra
well-formedness or code-canonicality premise. -/
theorem diagCode_decodes (n c : ℕ) :
    ∃ φ, decodeNFormula c = some φ ∧
      decodeNFormula (diagCode n c) = some (substZeroFormula n φ) := by
  obtain ⟨φ, rfl⟩ := encodeNFormula_surjective c
  exact ⟨φ, decode_encodeNFormula φ, decode_diagCode n φ⟩

/-- General code graph: free registers 0,1,2 are the numeral, input formula
code and resulting formula code. Registers 20--24 are local to this graph. -/
def diagFormula : NFormula :=
  .existsReg 20 (.existsReg 21 (.existsReg 22 (.existsReg 23
    (.conj (pairFormula (.lit 1) (.times (.lit 4) (.ref 0)) (.ref 20))
      (.conj (.equal (.ref 21) (.times (.lit 5) (.ref 20)))
        (.conj (pairFormula (.ref 21) (.ref 1) (.ref 22))
          (.conj (.equal (.ref 23) (.plus (.times (.lit 5) (.ref 22)) (.lit 1)))
            (.existsReg 24
              (.conj (pairFormula (.lit 0) (.ref 23) (.ref 24))
                (.equal (.ref 2) (.plus (.times (.lit 5) (.ref 24)) (.lit 4))))))))))))

theorem number_diagFormula (ρ : ℕ → ℕ) :
    numberFormula ρ diagFormula ↔ ρ 2 = diagCode (ρ 0) (ρ 1) := by
  simp only [diagFormula, numberFormula, number_pairFormula, evalNumber]
  simp [diagCode]

/-- Diagonal code graph, with free input 0 and output 1. All temporary bindings
are confined to the graph; they do not bind variables in a sibling target. -/
def selfDiagFormula : NFormula :=
  .existsReg 20 (.existsReg 21 (.existsReg 22 (.existsReg 23
    (.conj (pairFormula (.lit 1) (.times (.lit 4) (.ref 0)) (.ref 20))
      (.conj (.equal (.ref 21) (.times (.lit 5) (.ref 20)))
        (.conj (pairFormula (.ref 21) (.ref 0) (.ref 22))
          (.conj (.equal (.ref 23) (.plus (.times (.lit 5) (.ref 22)) (.lit 1)))
            (.existsReg 24
              (.conj (pairFormula (.lit 0) (.ref 23) (.ref 24))
                (.equal (.ref 1) (.plus (.times (.lit 5) (.ref 24)) (.lit 4))))))))))))

theorem number_selfDiagFormula (ρ : ℕ → ℕ) :
    numberFormula ρ selfDiagFormula ↔ ρ 1 = selfDiagCode (ρ 0) := by
  simp only [selfDiagFormula, numberFormula, number_pairFormula, evalNumber]
  simp [selfDiagCode, diagCode]

/-- The target receives the diagonal code in register 1. It may use any other
register, including 0 and 20--24; graph-local binders do not capture the target. -/
def diagonalTemplate (target : NFormula) : NFormula :=
  .existsReg 1 (.conj selfDiagFormula target)

theorem number_diagonalTemplate (ρ : ℕ → ℕ) (target : NFormula) :
    numberFormula ρ (diagonalTemplate target) ↔
      numberFormula (Function.update ρ 1 (selfDiagCode (ρ 0))) target := by
  simp [diagonalTemplate, numberFormula, number_selfDiagFormula]

/-- Semantic fixed-point formula. It is a closed sentence only under appropriate
free-register restrictions on the target, not for an arbitrary target. -/
def diagonalFixedPoint (target : NFormula) : NFormula :=
  substZeroFormula (encodeNFormula (diagonalTemplate target)) (diagonalTemplate target)

/-- Exact diagonal equivalence for EVERY target. Register 0 contains the
original template code, while register 1 contains the resulting formula's own
code. The first update cannot be omitted for a target that reads register 0.
This is a semantic equivalence, not an internal derivability theorem. -/
-- Review role: MAIN | Logicality.NativeArithmetic.number_diagonalFixedPoint
theorem number_diagonalFixedPoint (ρ : ℕ → ℕ) (target : NFormula) :
    numberFormula ρ (diagonalFixedPoint target) ↔
      numberFormula
        (Function.update (Function.update ρ 0 (encodeNFormula (diagonalTemplate target)))
          1 (encodeNFormula (diagonalFixedPoint target))) target := by
  unfold diagonalFixedPoint
  rw [number_substZeroFormula, number_diagonalTemplate]
  simp only [Function.update_self, encode_selfSubstZeroFormula]

noncomputable section

/-- Native numeral binding retains the whole source state and uses the same
proved generated-numeral interpretation. -/
theorem native_bindNumeral {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (i n : ℕ) (φ : NFormula) :
    NativeFormula (prepareRegisters s ρ) (bindNumeral i n φ) ↔
      NativeFormula (prepareRegisters s (Function.update ρ i n)) φ :=
  (nativeFormula_prepare s ρ _).trans
    ((number_bindNumeral ρ i n φ).trans (nativeFormula_prepare s _ φ).symm)

theorem native_diagFormula {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) diagFormula ↔ ρ 2 = diagCode (ρ 0) (ρ 1) :=
  (nativeFormula_prepare s ρ _).trans (number_diagFormula ρ)

theorem native_selfDiagFormula {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) selfDiagFormula ↔ ρ 1 = selfDiagCode (ρ 0) :=
  (nativeFormula_prepare s ρ _).trans (number_selfDiagFormula ρ)

/-- Full native diagonal interpretation; neither a truth bit nor an external
model is supplied. Both register updates from the exact theorem are retained. -/
-- Review role: MAIN | Logicality.NativeArithmetic.native_diagonalFixedPoint
theorem native_diagonalFixedPoint {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (target : NFormula) :
    NativeFormula (prepareRegisters s ρ) (diagonalFixedPoint target) ↔
      NativeFormula
        (prepareRegisters s
          (Function.update (Function.update ρ 0 (encodeNFormula (diagonalTemplate target)))
            1 (encodeNFormula (diagonalFixedPoint target)))) target :=
  (nativeFormula_prepare s ρ _).trans
    ((number_diagonalFixedPoint ρ target).trans (nativeFormula_prepare s _ target).symm)

/-- Every admitted original state supplies its unchanged full reproductive
witness and exact target/diagonal equivalences at both endpoints. No assumption
that the arbitrary target is true is needed for these equivalences. -/
theorem diagonalFixedPoint_reproductive_iff {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (target : NFormula) :
    (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) ∧
    (NativeFormula (prepareRegisters s ρ) (diagonalFixedPoint target) ↔
      NativeFormula
        (prepareRegisters s
          (Function.update (Function.update ρ 0 (encodeNFormula (diagonalTemplate target)))
            1 (encodeNFormula (diagonalFixedPoint target)))) target) ∧
    (NativeFormula (prepareRegisters ((datum compact).successor s) ρ) (diagonalFixedPoint target) ↔
      NativeFormula
        (prepareRegisters s
          (Function.update (Function.update ρ 0 (encodeNFormula (diagonalTemplate target)))
            1 (encodeNFormula (diagonalFixedPoint target)))) target) := by
  have he : (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) := by
    rw [← successor_prepareRegisters]
    exact (executionDatum compact).successor_event ((prepareRegisters_admissible_iff s ρ).2 hs)
  exact ⟨he, native_diagonalFixedPoint s ρ target,
    (nativeFormula_event _ _ he _).trans (native_diagonalFixedPoint s ρ target)⟩

/-- If the target holds at the specified two-register interpretation, the
corresponding diagonal formula has actual native truth at both full reproductive
endpoints. The target fact is an explicit hypothesis, not a claimed Gödel theorem. -/
theorem diagonalFixedPoint_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (target : NFormula)
    (h : NativeFormula
      (prepareRegisters s
        (Function.update (Function.update ρ 0 (encodeNFormula (diagonalTemplate target)))
          1 (encodeNFormula (diagonalFixedPoint target)))) target) :
    (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) ∧
    NativeFormula (prepareRegisters s ρ) (diagonalFixedPoint target) ∧
    NativeFormula (prepareRegisters ((datum compact).successor s) ρ) (diagonalFixedPoint target) := by
  obtain ⟨he, hl, hr⟩ := diagonalFixedPoint_reproductive_iff s hs ρ target
  exact ⟨he, hl.2 h, hr.2 h⟩

end
end Drk.Logicality.NativeArithmetic
