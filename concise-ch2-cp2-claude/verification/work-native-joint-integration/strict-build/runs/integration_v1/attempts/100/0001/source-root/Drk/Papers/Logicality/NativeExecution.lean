import Drk.Papers.Logicality.ArithmeticWitness

/-! Native arithmetic register evaluation. Registers are additional sections of
one complete reproductive state; every original section is recoverable. A write
computes with native evaluation, addition and scalar action. It is an explicit
calculation on a state, NOT a redefinition of the reproductive successor. The
simulation theorem is proved from these operations, not stipulated by encoding
the result of an external interpreter. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations Drk.FPL.GlobalReturnSuccessor

abbrev executionDatum (compact : Bool) : Datum := ⟨compact, ℕ ⊕ ℕ⟩

/-- A finite instruction names a register and a native arithmetic expression. -/
abbrev Instruction := ℕ × ATerm

/-- Executable numerical specification for comparison with the native run. -/
def evalNumber (ρ : ℕ → ℕ) : ATerm → ℕ
  | .lit n => n
  | .ref i => ρ i
  | .plus a b => evalNumber ρ a + evalNumber ρ b
  | .times a b => evalNumber ρ a * evalNumber ρ b

def runNumbers : List Instruction → (ℕ → ℕ) → (ℕ → ℕ)
  | [], ρ => ρ
  | (i, a) :: rest, ρ => runNumbers rest (Function.update ρ i (evalNumber ρ a))

def closedSyntax : ATerm → Bool
  | .lit _ => true
  | .ref _ => false
  | .plus a b => closedSyntax a && closedSyntax b
  | .times a b => closedSyntax a && closedSyntax b

theorem closedSyntax_iff (a : ATerm) :
    closedSyntax a = true ↔ ∃ n, closedValue a = some n := by
  induction a with
  | lit n => simp [closedSyntax, closedValue]
  | ref i => simp [closedSyntax, closedValue]
  | plus a b ha hb | times a b ha hb =>
    cases h₁ : closedValue a <;> cases h₂ : closedValue b <;>
      simp_all [closedSyntax, closedValue]

theorem evalNumber_closedValue (ρ : ℕ → ℕ) (a : ATerm) (n : ℕ)
    (h : closedValue a = some n) : evalNumber ρ a = n := by
  induction a generalizing n with
  | lit m => simpa [closedValue] using h
  | ref i => simp [closedValue] at h
  | plus a b ha hb | times a b ha hb =>
    cases h₁ : closedValue a <;> cases h₂ : closedValue b <;>
      simp [closedValue, h₁, h₂] at h
    subst n
    simp [evalNumber, ha _ h₁, hb _ h₂]

noncomputable section

def sourceView {compact : Bool} (t : (executionDatum compact).State) : (datum compact).State :=
  ⟨t.kernelIn, t.phase, t.direction, fun i => t.content (.inl i)⟩

def registerView {compact : Bool} (t : (executionDatum compact).State) : (datum compact).State :=
  ⟨t.kernelIn, t.phase, t.direction, fun i => t.content (.inr i)⟩

def prepareRegisters {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    (executionDatum compact).State :=
  ⟨s.kernelIn, s.phase, s.direction, Sum.elim s.content (naturalSection compact ∘ ρ)⟩

/-- Only the indicated register is written; source sections are retained. -/
def writeNative {compact : Bool} (t : (executionDatum compact).State) (i : ℕ)
    (f : sectionSpan compact) : (executionDatum compact).State :=
  ⟨t.kernelIn, t.phase, t.direction,
    Sum.elim (fun j => t.content (.inl j))
      (fun j => if j = i then f else t.content (.inr j))⟩

def writeArithmetic {compact : Bool} (t : (executionDatum compact).State) (i : ℕ)
    (a : ATerm) : (executionDatum compact).State :=
  writeNative t i (denoteA (registerView t) a)

def runNative {compact : Bool} : List Instruction → (executionDatum compact).State →
    (executionDatum compact).State
  | [], t => t
  | (i, a) :: rest, t => runNative rest (writeArithmetic t i a)

theorem sourceView_prepare {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    sourceView (prepareRegisters s ρ) = s := rfl

theorem sourceView_write {compact : Bool} (t : (executionDatum compact).State) (i : ℕ)
    (f : sectionSpan compact) : sourceView (writeNative t i f) = sourceView t := rfl

theorem registerView_write {compact : Bool} (t : (executionDatum compact).State)
    (i : ℕ) (a : ATerm) :
    registerView (writeArithmetic t i a) = replaceArithmetic (registerView t) i a := rfl

theorem prepareRegisters_admissible_iff {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) :
    (executionDatum compact).Admissible (prepareRegisters s ρ) ↔ (datum compact).Admissible s := by
  rw [Datum.admissible_iff, Datum.admissible_iff]
  rfl

theorem writeNative_admissible_iff {compact : Bool} (t : (executionDatum compact).State)
    (i : ℕ) (f : sectionSpan compact) :
    (executionDatum compact).Admissible (writeNative t i f) ↔
      (executionDatum compact).Admissible t := by
  rw [Datum.admissible_iff, Datum.admissible_iff]
  rfl

theorem sourceView_runNative {compact : Bool} (t : (executionDatum compact).State)
    (program : List Instruction) : sourceView (runNative program t) = sourceView t := by
  induction program generalizing t with
  | nil => rfl
  | cons op rest ih => exact (ih _).trans (sourceView_write t op.1 _)

theorem runNative_admissible_iff {compact : Bool} (t : (executionDatum compact).State)
    (program : List Instruction) :
    (executionDatum compact).Admissible (runNative program t) ↔
      (executionDatum compact).Admissible t := by
  induction program generalizing t with
  | nil => rfl
  | cons op rest ih => exact (ih _).trans (writeNative_admissible_iff t op.1 _)

theorem denoteA_prepare {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (a : ATerm) :
    denoteA (registerView (prepareRegisters s ρ)) a = naturalSection compact (evalNumber ρ a) := by
  induction a with
  | lit n => rfl
  | ref i => exact constantPart_scalarSection compact (ρ i)
  | plus a b ha hb =>
    simpa only [denoteA, evalNumber, ha, hb] using (naturalSection_add compact _ _).symm
  | times a b ha hb =>
    simpa only [denoteA, evalNumber, ha, hb] using (naturalSection_mul compact _ _).symm

theorem writeNative_prepare {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ)
    (i n : ℕ) :
    writeNative (prepareRegisters s ρ) i (naturalSection compact n) =
      prepareRegisters s (Function.update ρ i n) := by
  apply congrArg (fun c => State.mk s.kernelIn s.phase s.direction c)
  funext j
  cases j with
  | inl k => rfl
  | inr k => by_cases h : k = i <;> simp [prepareRegisters, Function.update, h]

theorem writeArithmetic_prepare {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (i : ℕ) (a : ATerm) :
    writeArithmetic (prepareRegisters s ρ) i a =
      prepareRegisters s (Function.update ρ i (evalNumber ρ a)) := by
  rw [writeArithmetic, denoteA_prepare, writeNative_prepare]

/-- Exact equality of COMPLETE states after actual native arithmetic evaluation. -/
-- Review role: MAIN | Logicality.NativeArithmetic.runNative_prepare
theorem runNative_prepare {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ)
    (program : List Instruction) :
    runNative program (prepareRegisters s ρ) = prepareRegisters s (runNumbers program ρ) := by
  induction program generalizing ρ with
  | nil => rfl
  | cons op rest ih =>
    simp only [runNative, runNumbers, writeArithmetic_prepare, ih]

theorem successor_prepareRegisters {compact : Bool} (s : (datum compact).State) (ρ : ℕ → ℕ) :
    (executionDatum compact).successor (prepareRegisters s ρ) =
      prepareRegisters ((datum compact).successor s) ρ := by
  apply congrArg (fun c => State.mk ((datum compact).successor s).kernelIn s.phase
    ((datum compact).successor s).direction c)
  funext j
  cases j with
  | inl i => rfl
  | inr i => exact sectionMap_scalarSection compact (stateGenerator s) (ρ i)

theorem successor_writeNative {compact : Bool} (t : (executionDatum compact).State)
    (i : ℕ) (f : sectionSpan compact) :
    (executionDatum compact).successor (writeNative t i f) =
      writeNative ((executionDatum compact).successor t) i
        (sectionMap compact (stateGenerator t) f) := by
  apply congrArg (fun c => State.mk ((executionDatum compact).successor t).kernelIn t.phase
    ((executionDatum compact).successor t).direction c)
  funext j
  cases j with
  | inl k => rfl
  | inr k =>
    change sectionMap compact (stateGenerator t) (if k = i then f else t.content (.inr k)) = _
    by_cases h : k = i
    · simp [h]
    · simp only [Sum.elim_inr, h, if_false]
      rfl

theorem successor_writeArithmetic {compact : Bool} (t : (executionDatum compact).State)
    (i : ℕ) (a : ATerm) :
    (executionDatum compact).successor (writeArithmetic t i a) =
      writeArithmetic ((executionDatum compact).successor t) i a := by
  rw [writeArithmetic, successor_writeNative]
  unfold writeArithmetic
  congr 1
  exact (denoteA_successor (registerView t) a).symm

theorem successor_runNative {compact : Bool} (t : (executionDatum compact).State)
    (program : List Instruction) :
    (executionDatum compact).successor (runNative program t) =
      runNative program ((executionDatum compact).successor t) := by
  induction program generalizing t with
  | nil => rfl
  | cons op rest ih =>
    simp only [runNative, ih, successor_writeArithmetic]

/-- Both endpoints obey the original Specification. This says the calculation
commutes with reproduction; it does not say a register write IS a reproductive step. -/
-- Review role: MAIN | Logicality.NativeArithmetic.runNative_event
theorem runNative_event {compact : Bool} (s t : (executionDatum compact).State)
    (program : List Instruction) (h : (executionDatum compact).Event s t) :
    (executionDatum compact).Event (runNative program s) (runNative program t) := by
  have hs := ((executionDatum compact).event_endpoints h).1
  have ht : t = (executionDatum compact).successor s :=
    (executionDatum compact).event_output_unique h ((executionDatum compact).successor_event hs)
  subst t
  rw [← successor_runNative]
  exact (executionDatum compact).successor_event ((runNative_admissible_iff s program).2 hs)

def closedCheckProgram (e : Equation) : List Instruction := [(0, e.1), (1, e.2)]

/-- Acceptance requires closed syntax and equality of the two computed native
registers. No external checker result is stored in this definition. -/
def NativeClosedAccept {compact : Bool} (s : (datum compact).State) (e : Equation) : Prop :=
  closedSyntax e.1 = true ∧ closedSyntax e.2 = true ∧
    (runNative (closedCheckProgram e) (prepareRegisters s (fun _ => 0))).content (.inr 0) =
    (runNative (closedCheckProgram e) (prepareRegisters s (fun _ => 0))).content (.inr 1)

/-- The actual numerical checker is reflected by native register calculation. -/
-- Review role: MAIN | Logicality.NativeArithmetic.checkClosed_iff_nativeExecution
theorem checkClosed_iff_nativeExecution {compact : Bool} (s : (datum compact).State)
    (e : Equation) : checkClosed e = true ↔ NativeClosedAccept s e := by
  cases hl : closedValue e.1 with
  | none => simp [checkClosed, hl, NativeClosedAccept, closedSyntax_iff]
  | some m =>
    cases hr : closedValue e.2 with
    | none => simp [checkClosed, hr, hl, NativeClosedAccept, closedSyntax_iff]
    | some n =>
      have hm (ρ : ℕ → ℕ) := evalNumber_closedValue ρ e.1 m hl
      have hn (ρ : ℕ → ℕ) := evalNumber_closedValue ρ e.2 n hr
      simp only [checkClosed, hl, hr, beq_iff_eq, NativeClosedAccept,
        closedSyntax_iff, Option.some.injEq, exists_eq', true_and, runNative_prepare,
        closedCheckProgram, runNumbers, hm, hn]
      change m = n ↔ naturalSection compact m = naturalSection compact n
      exact (naturalSection_injective compact).eq_iff.symm

end
end Drk.Logicality.NativeArithmetic
