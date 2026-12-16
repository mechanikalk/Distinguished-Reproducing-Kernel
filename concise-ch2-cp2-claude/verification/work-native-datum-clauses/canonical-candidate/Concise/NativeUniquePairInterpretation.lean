import Concise.NativeUniquePairSemantics
import Concise.NativeGeometryInterpretation

/-! Unique witnesses live in actual scalar sections of the existing execution
datum. Universal parameters and existential pairs both use those sections;
uniqueness compares the full sections, not merely their origin values. -/
noncomputable section
namespace Concise.NativeUniquePairInterpretation
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Drk.FPL.GlobalReturnSuccessor
open NativeGeometryCore NativeGeometrySemantics NativeGeometryPacket
open NativeGeometryInterpretation NativeIdealCore NativeIdealSemantics
open NativeUniquePairCore NativeUniquePairSemantics

def ScalarPair (compact : Bool) :=
  {z : sectionSpan compact × sectionSpan compact // ScalarSection z.1 ∧ ScalarSection z.2}

def scalarPair (compact : Bool) (z : ℂ × ℂ) : ScalarPair compact :=
  ⟨(scalarSection compact z.1, scalarSection compact z.2), ⟨z.1, rfl⟩, ⟨z.2, rfl⟩⟩

def readPair {compact : Bool} (z : ScalarPair compact) : ℂ × ℂ :=
  (readOrigin z.val.1, readOrigin z.val.2)

theorem readPair_scalarPair (compact : Bool) (z : ℂ × ℂ) :
    readPair (scalarPair compact z) = z := by
  simp [readPair, scalarPair, readOrigin_scalarSection]

theorem scalarPair_readPair {compact : Bool} (z : ScalarPair compact) :
    scalarPair compact (readPair z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · obtain ⟨a, ha⟩ := z.property.1
    change scalarSection compact (readOrigin z.val.1) = z.val.1
    rw [ha, readOrigin_scalarSection]
  · obtain ⟨b, hb⟩ := z.property.2
    change scalarSection compact (readOrigin z.val.2) = z.val.2
    rw [hb, readOrigin_scalarSection]

theorem scalarPair_injective (compact : Bool) : Function.Injective (scalarPair compact) := by
  intro z w h
  simpa only [readPair_scalarPair] using congrArg readPair h

def writePair {compact : Bool} (t : (executionDatum compact).State)
    (i j : Nat) (z : ScalarPair compact) : (executionDatum compact).State :=
  writeNative (writeNative t i z.val.1) j z.val.2

def NativeEquations {compact : Bool} (t : (executionDatum compact).State)
    (es : List NativeIdealCore.Equation) : Prop :=
  ∀ e ∈ es, evalNativeTerm t e.1 = evalNativeTerm t e.2

def NativeGuards {compact : Bool} (t : (executionDatum compact).State)
    (gs : Context) : Prop :=
  ∀ a ∈ gs, evalNativeTerm t a ≠ scalarSection compact 0

def NativeMatrix {compact : Bool} (p : Problem) (t : (executionDatum compact).State) : Prop :=
  (NativeGuards t p.guards ∧ NativeEquations t p.premises) →
    ∃! z : ScalarPair compact,
      NativeEquations (writePair t p.leftIndex p.rightIndex z) p.equations

def allNativeParameters {compact : Bool} : List Nat →
    ((executionDatum compact).State → Prop) → (executionDatum compact).State → Prop
  | [], body, t => body t
  | i :: indices, body, t => ∀ f : sectionSpan compact, ScalarSection f →
      allNativeParameters indices body (writeNative t i f)

def NativeProblem {compact : Bool} (p : Problem) (t : (executionDatum compact).State) : Prop :=
  allNativeParameters p.parameters (NativeMatrix p) t

theorem equations_meaning {compact : Bool} (t : (executionDatum compact).State)
    (es : List NativeIdealCore.Equation) : NativeEquations t es ↔ EqHolds (scalarValues t) es := by
  constructor <;> intro h e he
  · exact (scalarSection_injective compact) (by
      simpa only [term_meaning] using h e he)
  · simpa only [term_meaning] using congrArg (scalarSection compact) (h e he)

theorem guards_meaning {compact : Bool} (t : (executionDatum compact).State)
    (gs : Context) : NativeGuards t gs ↔ ContextHolds (scalarValues t) gs := by
  constructor <;> intro h a ha he
  · apply h a ha
    rw [term_meaning, he]
  · apply h a ha
    apply scalarSection_injective compact
    simpa only [term_meaning] using he

theorem scalarValues_writePair {compact : Bool} (t : (executionDatum compact).State)
    (i j : Nat) (z : ScalarPair compact) :
    scalarValues (writePair t i j z) = assignPair (scalarValues t) i j (readPair z) := by
  calc
    _ = scalarValues (writePair t i j (scalarPair compact (readPair z))) :=
      congrArg (fun w => scalarValues (writePair t i j w)) (scalarPair_readPair z).symm
    _ = _ := by simp only [writePair, scalarPair, scalarValues_write, assignPair]

theorem equations_writePair {compact : Bool} (t : (executionDatum compact).State)
    (i j : Nat) (z : ScalarPair compact) (es : List NativeIdealCore.Equation) :
    NativeEquations (writePair t i j z) es ↔
      EqHolds (assignPair (scalarValues t) i j (readPair z)) es := by
  rw [equations_meaning, scalarValues_writePair]

theorem uniquePair_iff (compact : Bool) (P : ScalarPair compact → Prop)
    (Q : ℂ × ℂ → Prop) (h : ∀ z, P (scalarPair compact z) ↔ Q z) :
    (∃! z, P z) ↔ ∃! z, Q z := by
  constructor
  · rintro ⟨z, hz, hu⟩
    refine ⟨readPair z, ?_, ?_⟩
    · exact (h _).1 (by simpa only [scalarPair_readPair] using hz)
    · intro w hw
      have he := congrArg readPair (hu (scalarPair compact w) ((h w).2 hw))
      simpa only [readPair_scalarPair] using he
  · rintro ⟨z, hz, hu⟩
    refine ⟨scalarPair compact z, (h z).2 hz, ?_⟩
    intro w hw
    have hq : Q (readPair w) := (h _).1 (by simpa only [scalarPair_readPair] using hw)
    have he := congrArg (scalarPair compact) (hu (readPair w) hq)
    simpa only [scalarPair_readPair] using he

theorem matrix_meaning {compact : Bool} (p : Problem) (t : (executionDatum compact).State) :
    NativeMatrix p t ↔ evalMatrix p (scalarValues t) := by
  unfold NativeMatrix evalMatrix
  rw [guards_meaning, equations_meaning]
  apply imp_congr_right
  intro _
  apply uniquePair_iff compact
  intro z
  rw [equations_writePair, readPair_scalarPair]

theorem parameters_meaning {compact : Bool} (indices : List Nat)
    (nativeBody : (executionDatum compact).State → Prop) (body : (Nat → ℂ) → Prop)
    (h : ∀ t, nativeBody t ↔ body (scalarValues t)) (t : (executionDatum compact).State) :
    allNativeParameters indices nativeBody t ↔ allParameters indices body (scalarValues t) := by
  induction indices generalizing t with
  | nil => exact h t
  | cons i indices ih =>
    constructor
    · intro hn c
      have hc := (ih (writeNative t i (scalarSection compact c))).1
        (hn (scalarSection compact c) ⟨c, rfl⟩)
      simpa only [scalarValues_write] using hc
    · intro hn f hf
      obtain ⟨c, rfl⟩ := hf
      apply (ih _).2
      simpa only [scalarValues_write] using hn c

theorem problem_meaning {compact : Bool} (p : Problem) (t : (executionDatum compact).State) :
    NativeProblem p t ↔ evalProblem p (scalarValues t) :=
  parameters_meaning p.parameters (NativeMatrix p) (evalMatrix p) (matrix_meaning p) t

theorem problem_packet_view {compact : Bool} (p : Problem) (s : (datum compact).State)
    (ρ : Nat → ℂ) (q n : Nat) :
    NativeProblem p (valuationView (packet s ρ q n)) ↔ evalProblem p ρ := by
  rw [valuationView_packet, problem_meaning, scalarValues_prepare]

end Concise.NativeUniquePairInterpretation
