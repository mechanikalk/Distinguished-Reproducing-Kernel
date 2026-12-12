import Drk.Papers.Logicality.FormulaWitness

/-! Whole reproductive packets for geometric syntax and arbitrary scalar
valuations. This extends the stored language, preserving the existing datum,
its source sections, admission and successor. Scalar foundations remain. -/
noncomputable section
namespace Concise.NativeGeometryPacket
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Drk.FPL.GlobalReturnSuccessor

def prepareScalars {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ) :
    (executionDatum compact).State :=
  ⟨s.kernelIn, s.phase, s.direction, Sum.elim s.content (scalarSection compact ∘ ρ)⟩

def codedValues (ρ : Nat → ℂ) (proofCode formulaCode : Nat) : Nat → ℂ
  | 0 => formulaCode
  | 1 => proofCode
  | n + 2 => ρ n

def packet {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (proofCode formulaCode : Nat) : (executionDatum compact).State :=
  prepareScalars s (codedValues ρ proofCode formulaCode)

def valuationView {compact : Bool} (t : (executionDatum compact).State) :
    (executionDatum compact).State :=
  ⟨t.kernelIn, t.phase, t.direction,
    Sum.elim (fun i => t.content (.inl i)) (fun i => t.content (.inr (i + 2)))⟩

theorem sourceView_prepare {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ) :
    sourceView (prepareScalars s ρ) = s := rfl

theorem sourceView_packet {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q f : Nat) : sourceView (packet s ρ q f) = s := rfl

theorem valuationView_packet {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q f : Nat) : valuationView (packet s ρ q f) = prepareScalars s ρ := rfl

theorem formula_section {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q f : Nat) : (packet s ρ q f).content (.inr 0) = naturalSection compact f := rfl

theorem proof_section {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q f : Nat) : (packet s ρ q f).content (.inr 1) = naturalSection compact q := rfl

theorem valuation_section {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q f n : Nat) : (packet s ρ q f).content (.inr (n + 2)) =
      scalarSection compact (ρ n) := rfl

theorem prepare_readout {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (n : Nat) : readOrigin ((prepareScalars s ρ).content (.inr n)) = ρ n :=
  readOrigin_scalarSection compact _

theorem packet_injective (compact : Bool) : Function.Injective
    (fun v : (datum compact).State × (Nat → ℂ) × Nat × Nat =>
      packet v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  rintro ⟨s, ρ, q, f⟩ ⟨t, σ, r, g⟩ h
  have hs : s = t := congrArg sourceView h
  have hρ : ρ = σ := by
    funext n
    exact scalarSection_injective compact
      (congrArg (fun u : (executionDatum compact).State => u.content (.inr (n + 2))) h)
  have hq : q = r := naturalSection_injective compact
    (congrArg (fun u : (executionDatum compact).State => u.content (.inr 1)) h)
  have hf : f = g := naturalSection_injective compact
    (congrArg (fun u : (executionDatum compact).State => u.content (.inr 0)) h)
  exact Prod.ext hs (Prod.ext hρ (Prod.ext hq hf))

theorem prepare_admissible_iff {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ) :
    (executionDatum compact).Admissible (prepareScalars s ρ) ↔
      (datum compact).Admissible s := by
  rw [Datum.admissible_iff, Datum.admissible_iff]
  rfl

theorem packet_admissible_iff {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q f : Nat) : (executionDatum compact).Admissible (packet s ρ q f) ↔
      (datum compact).Admissible s := prepare_admissible_iff s _

theorem write_prepare {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (i : Nat) (c : ℂ) :
    writeNative (prepareScalars s ρ) i (scalarSection compact c) =
      prepareScalars s (Function.update ρ i c) := by
  apply congrArg (fun values => State.mk s.kernelIn s.phase s.direction values)
  funext j
  cases j with
  | inl n => rfl
  | inr n => by_cases h : n = i <;> simp [prepareScalars, Function.update, h]

theorem successor_prepare {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ) :
    (executionDatum compact).successor (prepareScalars s ρ) =
      prepareScalars ((datum compact).successor s) ρ := by
  apply congrArg (fun values => State.mk ((datum compact).successor s).kernelIn s.phase
    ((datum compact).successor s).direction values)
  funext j
  cases j with
  | inl i => rfl
  | inr i => exact sectionMap_scalarSection compact (stateGenerator s) (ρ i)

theorem successor_packet {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q f : Nat) : (executionDatum compact).successor (packet s ρ q f) =
      packet ((datum compact).successor s) ρ q f := successor_prepare s _

theorem orbit_packet {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q f n : Nat) : (executionDatum compact).orbit n (packet s ρ q f) =
      packet ((datum compact).orbit n s) ρ q f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Datum.orbit, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, successor_packet]

theorem packet_event_iff {compact : Bool} (s t : (datum compact).State) (ρ : Nat → ℂ)
    (q f : Nat) :
    (executionDatum compact).Event (packet s ρ q f) (packet t ρ q f) ↔
      (datum compact).Event s t := by
  constructor
  · intro h
    have hs := (packet_admissible_iff s ρ q f).1
      ((executionDatum compact).event_endpoints h).1
    have hu := (executionDatum compact).event_output_unique h
      ((executionDatum compact).successor_event ((packet_admissible_iff s ρ q f).2 hs))
    rw [successor_packet] at hu
    have ht : t = (datum compact).successor s := congrArg sourceView hu
    rw [ht]
    exact (datum compact).successor_event hs
  · intro h
    have hs := ((datum compact).event_endpoints h).1
    have ht := (datum compact).event_output_unique h ((datum compact).successor_event hs)
    rw [ht, ← successor_packet]
    exact (executionDatum compact).successor_event ((packet_admissible_iff s ρ q f).2 hs)

theorem packet_four_returns {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) (q f : Nat) :
    (executionDatum compact).orbit 4 (packet s ρ q f) = packet s ρ q f := by
  rw [orbit_packet, (datum compact).four_returns hs]

theorem packet_source_history {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ)
    (q f n j : Nat) :
    ((executionDatum compact).orbit n (packet s ρ q f)).content (.inl j) =
      ((datum compact).orbit n s).content j := by
  rw [orbit_packet]
  rfl

end Concise.NativeGeometryPacket
