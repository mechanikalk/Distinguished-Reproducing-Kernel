import Drk.Papers.Logicality.FormulaDiagonal
import Drk.Papers.Logicality.FormulaWitness

/-! Syntactic free-register accounting for the existing quantified formulas.
Meaning depends only on free registers, with bound-register shadowing proved.
These are derived syntax/interpretation facts, not additional datum fields. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- The actual register references in an arithmetic term. -/
def termRegisters : ATerm → Finset ℕ
  | .lit _ => ∅
  | .ref i => {i}
  | .plus a b => termRegisters a ∪ termRegisters b
  | .times a b => termRegisters a ∪ termRegisters b

/-- Free registers in the existing formula grammar; a binder removes its index. -/
def formulaRegisters : NFormula → Finset ℕ
  | .equal a b => termRegisters a ∪ termRegisters b
  | .conj a b => formulaRegisters a ∪ formulaRegisters b
  | .disj a b => formulaRegisters a ∪ formulaRegisters b
  | .neg a => formulaRegisters a
  | .existsReg i body => (formulaRegisters body).erase i

/-- Term evaluation uses exactly its syntactically occurring registers. -/
theorem evalNumber_congr_registers (a : ATerm) (ρ σ : ℕ → ℕ)
    (h : ∀ i ∈ termRegisters a, ρ i = σ i) :
    evalNumber ρ a = evalNumber σ a := by
  induction a with
  | lit _ => rfl
  | ref i => exact h i (by simp [termRegisters])
  | plus a b ha hb | times a b ha hb =>
    have hleft : ∀ i ∈ termRegisters a, ρ i = σ i :=
      fun i hi => h i (Finset.mem_union_left _ hi)
    have hright : ∀ i ∈ termRegisters b, ρ i = σ i :=
      fun i hi => h i (Finset.mem_union_right _ hi)
    simp only [evalNumber, ha hleft, hb hright]

/-- Bound-register updates agree on the free registers of a formula body. -/
theorem numberFormula_congr_registers (φ : NFormula) (ρ σ : ℕ → ℕ)
    (h : ∀ i ∈ formulaRegisters φ, ρ i = σ i) :
    numberFormula ρ φ ↔ numberFormula σ φ := by
  induction φ generalizing ρ σ with
  | equal a b =>
    have ha : evalNumber ρ a = evalNumber σ a :=
      evalNumber_congr_registers a ρ σ (fun i hi => h i (Finset.mem_union_left _ hi))
    have hb : evalNumber ρ b = evalNumber σ b :=
      evalNumber_congr_registers b ρ σ (fun i hi => h i (Finset.mem_union_right _ hi))
    simp only [numberFormula, ha, hb]
  | conj a b ha hb | disj a b ha hb =>
    have hleft : ∀ i ∈ formulaRegisters a, ρ i = σ i :=
      fun i hi => h i (Finset.mem_union_left _ hi)
    have hright : ∀ i ∈ formulaRegisters b, ρ i = σ i :=
      fun i hi => h i (Finset.mem_union_right _ hi)
    simp only [numberFormula, ha ρ σ hleft, hb ρ σ hright]
  | neg a ha => exact not_congr (ha ρ σ h)
  | existsReg i body ih =>
    simp only [numberFormula]
    apply exists_congr
    intro n
    apply ih
    intro j hj
    by_cases he : j = i
    · subst j; simp only [Function.update_self]
    · simp only [Function.update_of_ne he]
      exact h j (Finset.mem_erase.mpr ⟨he, hj⟩)

/-- Updating a register absent from the free syntax does not change meaning. -/
theorem numberFormula_update_not_free (φ : NFormula) (ρ : ℕ → ℕ) (i n : ℕ)
    (hi : i ∉ formulaRegisters φ) :
    numberFormula (Function.update ρ i n) φ ↔ numberFormula ρ φ := by
  apply numberFormula_congr_registers
  intro j hj
  have hji : j ≠ i := by
    intro he
    subst j
    exact hi hj
  simp only [Function.update_of_ne hji]

/-- A syntactically closed formula has environment-independent meaning. -/
theorem numberFormula_closed (φ : NFormula) (hφ : formulaRegisters φ = ∅)
    (ρ σ : ℕ → ℕ) : numberFormula ρ φ ↔ numberFormula σ φ := by
  apply numberFormula_congr_registers
  intro i hi
  rw [hφ] at hi
  exact False.elim (Finset.notMem_empty i hi)

/-- Closed-formula invariance is derived for native prepared full states. -/
theorem nativeFormula_closed {compact : Bool} (s t : (datum compact).State)
    (φ : NFormula) (hφ : formulaRegisters φ = ∅) (ρ σ : ℕ → ℕ) :
    NativeFormula (prepareRegisters s ρ) φ ↔ NativeFormula (prepareRegisters t σ) φ :=
  (nativeFormula_prepare s ρ φ).trans
    ((numberFormula_closed φ hφ ρ σ).trans (nativeFormula_prepare t σ φ).symm)

/-- The binding wrapper removes exactly the instantiated free register. -/
theorem formulaRegisters_bindNumeral (i n : ℕ) (φ : NFormula) :
    formulaRegisters (bindNumeral i n φ) = (formulaRegisters φ).erase i := by
  ext j
  simp [bindNumeral, formulaRegisters, termRegisters]

theorem formulaRegisters_diagFormula : formulaRegisters diagFormula = {0, 1, 2} := by
  decide

theorem formulaRegisters_selfDiagFormula : formulaRegisters selfDiagFormula = {0, 1} := by
  decide

/-- The exact remaining free registers of the parameterized diagonal formula.
This theorem, not the name of the construction, determines closedness. -/
theorem formulaRegisters_diagonalFixedPoint (target : NFormula) :
    formulaRegisters (diagonalFixedPoint target) =
      ((formulaRegisters target).erase 1).erase 0 := by
  unfold diagonalFixedPoint substZeroFormula
  rw [formulaRegisters_bindNumeral]
  simp only [diagonalTemplate, formulaRegisters, formulaRegisters_selfDiagFormula]
  ext i
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The usual single-code-input semantic diagonal identity. The syntactic
nonoccurrence condition is explicit and is discharged for single-input targets.
It is not an assumed axiom or an internal derivability statement. -/
theorem number_diagonalFixedPoint_fresh (ρ : ℕ → ℕ) (target : NFormula)
    (hzero : 0 ∉ formulaRegisters target) :
    numberFormula ρ (diagonalFixedPoint target) ↔
      numberFormula (Function.update ρ 1 (encodeNFormula (diagonalFixedPoint target))) target := by
  apply (number_diagonalFixedPoint ρ target).trans
  apply numberFormula_congr_registers
  intro i hi
  have hi0 : i ≠ 0 := by
    intro he
    subst i
    exact hzero hi
  by_cases hi1 : i = 1
  · subst i; simp only [Function.update_self]
  · simp only [Function.update_of_ne hi0, Function.update_of_ne hi1]

/-- If the code input is the only free register, the produced formula is an
actual closed sentence. This is proved from its syntax, not stipulated. -/
theorem diagonalFixedPoint_closed (target : NFormula)
    (hinput : formulaRegisters target ⊆ {1}) :
    formulaRegisters (diagonalFixedPoint target) = ∅ := by
  rw [formulaRegisters_diagonalFixedPoint]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨_, hi⟩ := Finset.mem_erase.mp hi
  obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
  exact hne (Finset.mem_singleton.mp (hinput hi))

/-- A single-input target gives a closed sentence with the exact semantic
self-code equivalence, without identifying any proof predicate or theory. -/
-- Review role: MAIN | Logicality.NativeArithmetic.closed_diagonalFixedPoint
theorem closed_diagonalFixedPoint (ρ : ℕ → ℕ) (target : NFormula)
    (hinput : formulaRegisters target ⊆ {1}) :
    formulaRegisters (diagonalFixedPoint target) = ∅ ∧
    (numberFormula ρ (diagonalFixedPoint target) ↔
      numberFormula (Function.update ρ 1 (encodeNFormula (diagonalFixedPoint target))) target) := by
  refine ⟨diagonalFixedPoint_closed target hinput, number_diagonalFixedPoint_fresh ρ target ?_⟩
  intro hz
  have hh : (0 : ℕ) = 1 := Finset.mem_singleton.mp (hinput hz)
  omega

/-- Native closed-sentence diagonal interpretation uses the same whole source
state and generated numeral family. It makes no claim of unprovability. -/
theorem native_closed_diagonalFixedPoint {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (target : NFormula) (hinput : formulaRegisters target ⊆ {1}) :
    formulaRegisters (diagonalFixedPoint target) = ∅ ∧
    (NativeFormula (prepareRegisters s ρ) (diagonalFixedPoint target) ↔
      NativeFormula
        (prepareRegisters s (Function.update ρ 1 (encodeNFormula (diagonalFixedPoint target))))
        target) := by
  obtain ⟨hc, hd⟩ := closed_diagonalFixedPoint ρ target hinput
  exact ⟨hc, (nativeFormula_prepare s ρ _).trans
    (hd.trans (nativeFormula_prepare s _ target).symm)⟩

/-- The diagonal's meaning is recovered from its actual stored syntax code and
native valuation. The target predicate is not assumed to describe provability. -/
theorem stored_diagonalFixedPoint_iff {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (target : NFormula) (hinput : formulaRegisters target ⊆ {1}) :
    StoredFormulaHolds (formulaPacket s ρ (diagonalFixedPoint target)) ↔
      numberFormula (Function.update ρ 1 (encodeNFormula (diagonalFixedPoint target))) target :=
  (storedFormulaHolds_packet_iff s ρ _).trans (closed_diagonalFixedPoint ρ target hinput).2

/-- Full reproductive interpretation of the stored CLOSED diagonal sentence.
The event uses only original source admission. Truth remains an exact equivalence
with the target, not an assumed or automatic Gödel unprovability conclusion. -/
-- Review role: MAIN | Logicality.NativeArithmetic.stored_diagonal_reproductive_iff
theorem stored_diagonal_reproductive_iff {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (target : NFormula)
    (hinput : formulaRegisters target ⊆ {1}) :
    formulaRegisters (diagonalFixedPoint target) = ∅ ∧
    (executionDatum compact).Event (formulaPacket s ρ (diagonalFixedPoint target))
      (formulaPacket ((datum compact).successor s) ρ (diagonalFixedPoint target)) ∧
    (formulaPacket s ρ (diagonalFixedPoint target)).content (.inr 0) =
      naturalSection compact (encodeNFormula (diagonalFixedPoint target)) ∧
    (StoredFormulaHolds (formulaPacket s ρ (diagonalFixedPoint target)) ↔
      numberFormula (Function.update ρ 1 (encodeNFormula (diagonalFixedPoint target))) target) ∧
    (StoredFormulaHolds (formulaPacket ((datum compact).successor s) ρ (diagonalFixedPoint target)) ↔
      numberFormula (Function.update ρ 1 (encodeNFormula (diagonalFixedPoint target))) target) :=
  ⟨diagonalFixedPoint_closed target hinput,
    (formulaPacket_event_iff _ _ ρ _).2 ((datum compact).successor_event hs),
    formulaPacket_code s ρ _, stored_diagonalFixedPoint_iff s ρ target hinput,
    stored_diagonalFixedPoint_iff ((datum compact).successor s) ρ target hinput⟩

/-- The actual complete history keeps the stored diagonal code and its exact
native meaning. No artificial history counter or growth premise is introduced. -/
theorem stored_diagonal_history_iff {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (target : NFormula)
    (hinput : formulaRegisters target ⊆ {1}) (n : ℕ) :
    (executionDatum compact).Event
      ((executionDatum compact).orbit n (formulaPacket s ρ (diagonalFixedPoint target)))
      ((executionDatum compact).orbit (n + 1) (formulaPacket s ρ (diagonalFixedPoint target))) ∧
    (((executionDatum compact).orbit n (formulaPacket s ρ (diagonalFixedPoint target))).content
      (.inr 0) = naturalSection compact (encodeNFormula (diagonalFixedPoint target))) ∧
    (StoredFormulaHolds
      ((executionDatum compact).orbit n (formulaPacket s ρ (diagonalFixedPoint target))) ↔
      numberFormula (Function.update ρ 1 (encodeNFormula (diagonalFixedPoint target))) target) := by
  refine ⟨(executionDatum compact).orbit_event
    ((formulaPacket_admissible_iff s ρ _).2 hs) n, ?_, ?_⟩
  · rw [orbit_formulaPacket]
    exact formulaPacket_code _ ρ _
  · rw [orbit_formulaPacket]
    exact stored_diagonalFixedPoint_iff _ ρ target hinput

end Drk.Logicality.NativeArithmetic
