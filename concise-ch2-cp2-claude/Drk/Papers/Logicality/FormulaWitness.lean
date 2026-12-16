import Drk.Papers.Logicality.FormulaCoding

/-! Actual stored quantified syntax and native interpretation in the unchanged
complete reproductive datum. Register zero contains the formula's native numeral
code; register n+1 contains valuation n; every original source section is retained.
Stored truth decodes the ACTUAL code section and interprets the recovered formula
in the shifted register view. No truth bit, proof status, semantic-model field,
new admission criterion or alternate successor is introduced. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations Drk.FPL.GlobalReturnSuccessor

noncomputable section

/-- Store the formula's real code before its valuation, while retaining the full
original state in the existing source side of the reproductive carrier. -/
def formulaPacket {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) : (executionDatum compact).State :=
  prepareRegisters s (fun i => match i with
    | 0 => encodeNFormula φ
    | n + 1 => ρ n)

/-- Remove the code position from the register view, keeping the whole original
source, kernel and frame. This is a readout of the same complete state. -/
def formulaPacketView {compact : Bool} (t : (executionDatum compact).State) :
    (executionDatum compact).State :=
  ⟨t.kernelIn, t.phase, t.direction,
    Sum.elim (fun n => t.content (.inl n)) (fun n => t.content (.inr (n + 1)))⟩

theorem formulaPacketView_packet {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) :
    formulaPacketView (formulaPacket s ρ φ) = prepareRegisters s ρ := rfl

theorem sourceView_formulaPacket {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) : sourceView (formulaPacket s ρ φ) = s := rfl

theorem sourceView_formulaPacketView {compact : Bool} (t : (executionDatum compact).State) :
    sourceView (formulaPacketView t) = sourceView t := rfl

/-- The stored code is the actual full native section, not just its scalar
readout or a separate parameter associated with the state. -/
theorem formulaPacket_code {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) :
    (formulaPacket s ρ φ).content (.inr 0) = naturalSection compact (encodeNFormula φ) := rfl

theorem formulaPacket_code_readOrigin {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) :
    readOrigin ((formulaPacket s ρ φ).content (.inr 0)) = (encodeNFormula φ : ℂ) :=
  readOrigin_scalarSection compact _

theorem formulaPacket_valuation {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) (n : ℕ) :
    (formulaPacket s ρ φ).content (.inr (n + 1)) = naturalSection compact (ρ n) := rfl

theorem formulaPacket_valuation_readOrigin {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) (n : ℕ) :
    readOrigin ((formulaPacket s ρ φ).content (.inr (n + 1))) = (ρ n : ℂ) :=
  readOrigin_scalarSection compact _

/-- No source state, valuation entry or formula syntax is erased by packing. -/
theorem formulaPacket_injective (compact : Bool) :
    Function.Injective (fun x : (datum compact).State × (ℕ → ℕ) × NFormula =>
      formulaPacket x.1 x.2.1 x.2.2) := by
  rintro ⟨s, ρ, φ⟩ ⟨t, σ, ψ⟩ h
  have hs : s = t := congrArg sourceView h
  have hr : ρ = σ := by
    funext n
    exact naturalSection_injective compact
      (congrArg (fun q : (executionDatum compact).State => q.content (.inr (n + 1))) h)
  have hp : φ = ψ := encodeNFormula_injective (naturalSection_injective compact
    (congrArg (fun q : (executionDatum compact).State => q.content (.inr 0)) h))
  exact Prod.ext hs (Prod.ext hr hp)

theorem formulaPacket_admissible_iff {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) :
    (executionDatum compact).Admissible (formulaPacket s ρ φ) ↔
      (datum compact).Admissible s :=
  prepareRegisters_admissible_iff s _

theorem formulaPacketView_admissible_iff {compact : Bool}
    (t : (executionDatum compact).State) :
    (executionDatum compact).Admissible (formulaPacketView t) ↔
      (executionDatum compact).Admissible t := by
  rw [Datum.admissible_iff, Datum.admissible_iff]
  rfl

/-- Exact equality of whole states under the same reproductive successor. -/
theorem successor_formulaPacket {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) :
    (executionDatum compact).successor (formulaPacket s ρ φ) =
      formulaPacket ((datum compact).successor s) ρ φ :=
  successor_prepareRegisters s _

theorem formulaPacketView_successor {compact : Bool} (t : (executionDatum compact).State) :
    formulaPacketView ((executionDatum compact).successor t) =
      (executionDatum compact).successor (formulaPacketView t) := by
  apply congrArg (fun c => State.mk ((executionDatum compact).successor t).kernelIn t.phase
    ((executionDatum compact).successor t).direction c)
  funext j
  cases j <;> rfl

/-- A packet event is precisely the full original reproductive event. The
syntax and valuation are carried by actual indexed sections of that event. -/
-- Review role: MAIN | Logicality.NativeArithmetic.formulaPacket_event_iff
theorem formulaPacket_event_iff {compact : Bool} (s t : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) :
    (executionDatum compact).Event (formulaPacket s ρ φ) (formulaPacket t ρ φ) ↔
      (datum compact).Event s t := by
  constructor
  · intro h
    have hs := (formulaPacket_admissible_iff s ρ φ).1
      ((executionDatum compact).event_endpoints h).1
    have hu := (executionDatum compact).event_output_unique h
      ((executionDatum compact).successor_event ((formulaPacket_admissible_iff s ρ φ).2 hs))
    rw [successor_formulaPacket] at hu
    have ht : t = (datum compact).successor s := congrArg sourceView hu
    rw [ht]
    exact (datum compact).successor_event hs
  · intro h
    have hs := ((datum compact).event_endpoints h).1
    have ht := (datum compact).event_output_unique h ((datum compact).successor_event hs)
    rw [ht, ← successor_formulaPacket]
    exact (executionDatum compact).successor_event ((formulaPacket_admissible_iff s ρ φ).2 hs)

theorem orbit_formulaPacket {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) (n : ℕ) :
    (executionDatum compact).orbit n (formulaPacket s ρ φ) =
      formulaPacket ((datum compact).orbit n s) ρ φ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Datum.orbit, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, successor_formulaPacket]

/-- Neither stored syntax nor iteration changes admission of the original
source. This is the existing complete-domain reflection theorem applied to the
actual packet carrier, not an independently declared authority predicate. -/
theorem formulaPacket_orbit_admissible_iff {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) (n : ℕ) :
    (executionDatum compact).Admissible
      ((executionDatum compact).orbit n (formulaPacket s ρ φ)) ↔
      (datum compact).Admissible s := by
  rw [(executionDatum compact).orbit_admissible_iff, formulaPacket_admissible_iff]

/-- Complete four-event return is inherited from the recent source proof. -/
theorem formulaPacket_four_returns {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (φ : NFormula) :
    (executionDatum compact).orbit 4 (formulaPacket s ρ φ) = formulaPacket s ρ φ := by
  rw [orbit_formulaPacket, (datum compact).four_returns hs]

/-- Stored truth recovers syntax from the actual numeral section before native
interpretation of the shifted register state. No Boolean status is stored. -/
def StoredFormulaHolds {compact : Bool} (t : (executionDatum compact).State) : Prop :=
  ∃ n φ, t.content (.inr 0) = naturalSection compact n ∧
    decodeNFormula n = some φ ∧ NativeFormula (formulaPacketView t) φ

/-- Exact interpretation of the ACTUAL stored formula and valuation. -/
-- Review role: MAIN | Logicality.NativeArithmetic.storedFormulaHolds_packet_iff
theorem storedFormulaHolds_packet_iff {compact : Bool} (s : (datum compact).State)
    (ρ : ℕ → ℕ) (φ : NFormula) :
    StoredFormulaHolds (formulaPacket s ρ φ) ↔ numberFormula ρ φ := by
  constructor
  · rintro ⟨n, ψ, hcode, hdecode, hmeaning⟩
    have hn : encodeNFormula φ = n := naturalSection_injective compact hcode
    rw [← hn, decode_encodeNFormula, Option.some.injEq] at hdecode
    subst ψ
    rw [formulaPacketView_packet] at hmeaning
    exact (nativeFormula_prepare s ρ φ).1 hmeaning
  · intro h
    exact ⟨encodeNFormula φ, φ, rfl, decode_encodeNFormula φ,
      (nativeFormula_prepare s ρ φ).2 h⟩

/-- Full native numeral equality is preserved and reflected by the admitted
successor, using the actual unitary section transport. Origin readout alone is
not used to infer that an arbitrary section is a stored numeral. -/
theorem formulaCode_successor_iff {compact : Bool} (t : (executionDatum compact).State)
    (ht : (executionDatum compact).Admissible t) (n : ℕ) :
    ((executionDatum compact).successor t).content (.inr 0) = naturalSection compact n ↔
      t.content (.inr 0) = naturalSection compact n := by
  have hf := ((executionDatum compact).admissible_iff t).1 ht
  have hU := sharedReturn_unitary t.phase t.direction hf.2.1 hf.2.2
  have hmap : sectionMap compact (stateGenerator t) (t.content (.inr 0)) =
      sectionMap compact (stateGenerator t) (naturalSection compact n) ↔
        t.content (.inr 0) = naturalSection compact n :=
    (sectionMap_injective compact (stateGenerator t) hU).eq_iff
  simpa only [naturalSection, sectionMap_scalarSection] using hmap

/-- Stored syntax and its native meaning are preserved and reflected together;
this applies to every admitted full candidate, not only constructor packets. -/
theorem storedFormulaHolds_successor_iff {compact : Bool} (t : (executionDatum compact).State)
    (ht : (executionDatum compact).Admissible t) :
    StoredFormulaHolds ((executionDatum compact).successor t) ↔ StoredFormulaHolds t := by
  unfold StoredFormulaHolds
  apply exists_congr
  intro n
  apply exists_congr
  intro φ
  rw [formulaCode_successor_iff t ht n, formulaPacketView_successor,
    nativeFormula_successor (formulaPacketView t) ((formulaPacketView_admissible_iff t).2 ht) φ]

theorem storedFormulaHolds_event_iff {compact : Bool} (s t : (executionDatum compact).State)
    (h : (executionDatum compact).Event s t) : StoredFormulaHolds t ↔ StoredFormulaHolds s := by
  have hs := ((executionDatum compact).event_endpoints h).1
  have ht := (executionDatum compact).event_output_unique h ((executionDatum compact).successor_event hs)
  rw [ht]
  exact storedFormulaHolds_successor_iff s hs

/-- Formula syntax is now an actual carried section, and truth is recovered by
decoding it and applying native interpretation at both complete event endpoints. -/
-- Review role: MAIN | Logicality.NativeArithmetic.formulaPacket_reproduction
theorem formulaPacket_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (φ : NFormula)
    (h : numberFormula ρ φ) :
    (executionDatum compact).Event (formulaPacket s ρ φ)
      (formulaPacket ((datum compact).successor s) ρ φ) ∧
    StoredFormulaHolds (formulaPacket s ρ φ) ∧
    StoredFormulaHolds (formulaPacket ((datum compact).successor s) ρ φ) ∧
    (formulaPacket s ρ φ).content (.inr 0) = naturalSection compact (encodeNFormula φ) ∧
    (formulaPacket ((datum compact).successor s) ρ φ).content (.inr 0) =
      naturalSection compact (encodeNFormula φ) :=
  ⟨(formulaPacket_event_iff _ _ ρ φ).2 ((datum compact).successor_event hs),
    (storedFormulaHolds_packet_iff s ρ φ).2 h,
    (storedFormulaHolds_packet_iff ((datum compact).successor s) ρ φ).2 h, rfl, rfl⟩

/-- Every whole-state history retains the actual stored formula code and derived
native truth; the history remains the original four-return construction. -/
theorem formulaPacket_history {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : ℕ → ℕ) (φ : NFormula)
    (h : numberFormula ρ φ) (n : ℕ) :
    (executionDatum compact).Event
      ((executionDatum compact).orbit n (formulaPacket s ρ φ))
      ((executionDatum compact).orbit (n + 1) (formulaPacket s ρ φ)) ∧
    StoredFormulaHolds ((executionDatum compact).orbit n (formulaPacket s ρ φ)) ∧
    (((executionDatum compact).orbit n (formulaPacket s ρ φ)).content (.inr 0) =
      naturalSection compact (encodeNFormula φ)) := by
  refine ⟨(executionDatum compact).orbit_event ((formulaPacket_admissible_iff s ρ φ).2 hs) n,
    ?_, ?_⟩
  · rw [orbit_formulaPacket]
    exact (storedFormulaHolds_packet_iff _ ρ φ).2 h
  · rw [orbit_formulaPacket]
    rfl

end
end Drk.Logicality.NativeArithmetic
