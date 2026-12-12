import Concise.NativeGeometryPacket
import Concise.NativeGeometryMeaning

/-! Geometric formulas interpreted in actual scalar sections of the same
reproductive state. Binders range over every complex scalar section, extending
the earlier numeral-only language. No formula truth is stored as a data field. -/
noncomputable section
namespace Concise.NativeGeometryInterpretation
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Drk.FPL.GlobalReturnSuccessor
open NativeGeometryCore NativeGeometryPacket NativeGeometrySemantics

def scalarValues {compact : Bool} (t : (executionDatum compact).State) : Nat → ℂ :=
  fun i => readOrigin (t.content (.inr i))

def ScalarSection {compact : Bool} (f : sectionSpan compact) : Prop :=
  ∃ c : ℂ, f = scalarSection compact c

def evalNativeTerm {compact : Bool} (t : (executionDatum compact).State) :
    NativeGeometryCore.Term → sectionSpan compact
  | .var i => constantPart (t.content (.inr i))
  | .zero => scalarSection compact 0
  | .one => scalarSection compact 1
  | .neg a => -evalNativeTerm t a
  | .add a b => evalNativeTerm t a + evalNativeTerm t b
  | .mul a b => sectionProduct (evalNativeTerm t a) (evalNativeTerm t b)
  | .inv a => scalarSection compact (readOrigin (evalNativeTerm t a))⁻¹
  | .conj a => scalarSection compact (star (readOrigin (evalNativeTerm t a)))

def NativeFormula {compact : Bool} (t : (executionDatum compact).State) : Formula → Prop
  | .eq a b => evalNativeTerm t a = evalNativeTerm t b
  | .nonzero a => evalNativeTerm t a ≠ scalarSection compact 0
  | .conj a b => NativeFormula t a ∧ NativeFormula t b
  | .imp a b => NativeFormula t a → NativeFormula t b
  | .all i body => ∀ f : sectionSpan compact, ScalarSection f →
      NativeFormula (writeNative t i f) body

theorem term_meaning {compact : Bool} (t : (executionDatum compact).State) (a : NativeGeometryCore.Term) :
    evalNativeTerm t a = scalarSection compact (evalTerm (scalarValues t) a) := by
  induction a with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | neg a ih =>
    simp only [evalNativeTerm, evalTerm, ih]
    exact (neg_smul (evalTerm (scalarValues t) a) (originSection compact)).symm
  | add a b ha hb =>
    simp only [evalNativeTerm, evalTerm, ha, hb, scalarSection_add]
  | mul a b ha hb =>
    simp only [evalNativeTerm, evalTerm, ha, hb, sectionProduct_scalarSection]
  | inv a ih => simp only [evalNativeTerm, evalTerm, ih, readOrigin_scalarSection]
  | conj a ih => simp only [evalNativeTerm, evalTerm, ih, readOrigin_scalarSection]

theorem term_is_scalar {compact : Bool} (t : (executionDatum compact).State) (a : NativeGeometryCore.Term) :
    ScalarSection (evalNativeTerm t a) :=
  ⟨evalTerm (scalarValues t) a, term_meaning t a⟩

theorem scalarValues_prepare {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ) :
    scalarValues (prepareScalars s ρ) = ρ := by
  funext i
  exact prepare_readout s ρ i

theorem scalarValues_write {compact : Bool} (t : (executionDatum compact).State)
    (i : Nat) (c : ℂ) : scalarValues (writeNative t i (scalarSection compact c)) =
      Function.update (scalarValues t) i c := by
  funext j
  by_cases h : j = i <;>
    simp [scalarValues, writeNative, Function.update, h, readOrigin_scalarSection]

/-- Full scalar-section equality, implication and quantification agree with
the algebraic interpreter. This applies to every actual state, not just packets. -/
theorem formula_meaning {compact : Bool} (t : (executionDatum compact).State)
    (f : Formula) : NativeFormula t f ↔ evalFormula (scalarValues t) f := by
  induction f generalizing t with
  | eq a b =>
    simp only [NativeFormula, evalFormula, term_meaning]
    exact (scalarSection_injective compact).eq_iff
  | nonzero a =>
    simp only [NativeFormula, evalFormula, term_meaning]
    exact not_congr (scalarSection_injective compact).eq_iff
  | conj a b ha hb => simp only [NativeFormula, evalFormula, ha, hb]
  | imp a b ha hb => simp only [NativeFormula, evalFormula, ha, hb]
  | all i f ih =>
    change (∀ g : sectionSpan compact, ScalarSection g →
      NativeFormula (writeNative t i g) f) ↔
        ∀ c : ℂ, evalFormula (Function.update (scalarValues t) i c) f
    constructor
    · intro h c
      have hc := h (scalarSection compact c) ⟨c, rfl⟩
      rw [ih, scalarValues_write] at hc
      exact hc
    · intro h g hg
      obtain ⟨c, rfl⟩ := hg
      rw [ih, scalarValues_write]
      exact h c

theorem formula_prepare {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (f : Formula) : NativeFormula (prepareScalars s ρ) f ↔ evalFormula ρ f := by
  rw [formula_meaning, scalarValues_prepare]

theorem formula_packet_view {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q n : Nat) (f : Formula) : NativeFormula (valuationView (packet s ρ q n)) f ↔
      evalFormula ρ f := by
  rw [valuationView_packet, formula_prepare]

/-- The binder covers every scalar section, not only the generated numerals. -/
theorem all_scalar_sections {compact : Bool} (t : (executionDatum compact).State)
    (i : Nat) (f : Formula) : NativeFormula t (.all i f) ↔
      ∀ c : ℂ, NativeFormula (writeNative t i (scalarSection compact c)) f := by
  constructor
  · intro h c
    exact h _ ⟨c, rfl⟩
  · intro h g hg
    obtain ⟨c, rfl⟩ := hg
    exact h c

end Concise.NativeGeometryInterpretation
