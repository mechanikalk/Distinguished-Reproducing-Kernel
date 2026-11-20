import Drk.Papers.Logicality.InternalRepresentation
import Drk.Papers.Logicality.KernelOrbit

/-! Event-certified satisfaction on the complete reproductive datum.

The event and native interpretation are explicit conjuncts. Their exact bridge
retains source admission as well as arithmetic truth; it does not infer all
truth from reproduction or put a source-admission oracle into NFormula.
Stored formulas and certificates retain the complete original source. A
certificate packet interprets its formula at its actual augmented valuation.
These results are not an internal arithmetization of source admission or a
self-authority theorem for either proof calculus.
-/

noncomputable section

namespace Drk.Logicality.NativeArithmetic

open NativeEquations Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor

/-- Native satisfaction carried by an actual event of the full specification. -/
def ReproductiveFormulaHolds {compact : Bool}
    (t : (executionDatum compact).State) (φ : NFormula) : Prop :=
  (executionDatum compact).Reproduces t ∧ NativeFormula t φ

theorem reproductiveFormulaHolds_iff_admissible {compact : Bool}
    (t : (executionDatum compact).State) (φ : NFormula) :
    ReproductiveFormulaHolds t φ ↔
      (executionDatum compact).Admissible t ∧ NativeFormula t φ := by
  rw [ReproductiveFormulaHolds, ← (executionDatum compact).admissible_iff_reproduces]

/-- The source and truth requirements remain separate, with neither supplied
as an atom of the arithmetic formula language. -/
theorem reproductiveFormulaHolds_prepare_iff {compact : Bool}
    (s : (datum compact).State) (ρ : ℕ → ℕ) (φ : NFormula) :
    ReproductiveFormulaHolds (prepareRegisters s ρ) φ ↔
      (datum compact).Admissible s ∧ numberFormula ρ φ := by
  rw [reproductiveFormulaHolds_iff_admissible, prepareRegisters_admissible_iff,
    nativeFormula_prepare]

theorem reproductiveFormulaHolds_prepare_specification_iff {compact : Bool}
    (s : (datum compact).State) (ρ : ℕ → ℕ) (φ : NFormula) :
    ReproductiveFormulaHolds (prepareRegisters s ρ) φ ↔
      (s.kernelIn = (datum compact).basis ∧ ValidFrame s) ∧ numberFormula ρ φ := by
  rw [reproductiveFormulaHolds_prepare_iff, (datum compact).admissible_iff]
  rfl

/-- The same formula holds at both complete endpoints of the witnessing event. -/
theorem reproductiveFormulaHolds_event_witness_iff {compact : Bool}
    (t : (executionDatum compact).State) (φ : NFormula) :
    ReproductiveFormulaHolds t φ ↔
      ∃ u, (executionDatum compact).Event t u ∧ NativeFormula t φ ∧ NativeFormula u φ := by
  constructor
  · rintro ⟨⟨u, hu⟩, hφ⟩
    exact ⟨u, hu, hφ, (nativeFormula_event t u hu φ).2 hφ⟩
  · rintro ⟨u, hu, hφ, _⟩
    exact ⟨⟨u, hu⟩, hφ⟩

/-- No admission premise is hidden: satisfaction itself supplies admission for
the native transport theorem, and admission is reflected by the successor. -/
theorem reproductiveFormulaHolds_successor_iff {compact : Bool}
    (t : (executionDatum compact).State) (φ : NFormula) :
    ReproductiveFormulaHolds ((executionDatum compact).successor t) φ ↔
      ReproductiveFormulaHolds t φ := by
  rw [reproductiveFormulaHolds_iff_admissible, reproductiveFormulaHolds_iff_admissible,
    (executionDatum compact).successor_admissible_iff]
  constructor
  · rintro ⟨ht, hφ⟩
    exact ⟨ht, (nativeFormula_successor t ht φ).1 hφ⟩
  · rintro ⟨ht, hφ⟩
    exact ⟨ht, (nativeFormula_successor t ht φ).2 hφ⟩

theorem reproductiveFormulaHolds_event_iff {compact : Bool}
    (s t : (executionDatum compact).State) (h : (executionDatum compact).Event s t)
    (φ : NFormula) : ReproductiveFormulaHolds t φ ↔ ReproductiveFormulaHolds s φ := by
  have hs := ((executionDatum compact).event_endpoints h).1
  have ht := (executionDatum compact).event_output_unique h
    ((executionDatum compact).successor_event hs)
  rw [ht]
  exact reproductiveFormulaHolds_successor_iff s φ

theorem reproductiveFormulaHolds_orbit_iff {compact : Bool}
    (t : (executionDatum compact).State) (φ : NFormula) (n : ℕ) :
    ReproductiveFormulaHolds ((executionDatum compact).orbit n t) φ ↔
      ReproductiveFormulaHolds t φ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [Datum.orbit, Function.iterate_succ_apply'] using
      (reproductiveFormulaHolds_successor_iff ((executionDatum compact).orbit n t) φ).trans ih

theorem reproductiveFormulaHolds_history {compact : Bool}
    (t : (executionDatum compact).State) (φ : NFormula)
    (h : ReproductiveFormulaHolds t φ) (n : ℕ) :
    (executionDatum compact).Event ((executionDatum compact).orbit n t)
      ((executionDatum compact).orbit (n + 1) t) ∧
    ReproductiveFormulaHolds ((executionDatum compact).orbit n t) φ ∧
    ReproductiveFormulaHolds ((executionDatum compact).orbit (n + 1) t) φ :=
  ⟨(executionDatum compact).orbit_event
      ((reproductiveFormulaHolds_iff_admissible t φ).1 h).1 n,
    (reproductiveFormulaHolds_orbit_iff t φ n).2 h,
    (reproductiveFormulaHolds_orbit_iff t φ (n + 1)).2 h⟩

/-- Every source section is recovered, and the endpoint is the prepared actual
source successor. This quantifies over every source satisfying the full datum. -/
theorem reproductiveFormulaHolds_prepare_full_source {compact : Bool}
    (s : (datum compact).State) (ρ : ℕ → ℕ) (φ : NFormula)
    (h : ReproductiveFormulaHolds (prepareRegisters s ρ) φ) :
    sourceView (prepareRegisters s ρ) = s ∧
    sourceView (prepareRegisters ((datum compact).successor s) ρ) =
      (datum compact).successor s ∧
    (executionDatum compact).Event (prepareRegisters s ρ)
      (prepareRegisters ((datum compact).successor s) ρ) ∧
    NativeFormula (prepareRegisters s ρ) φ ∧
    NativeFormula (prepareRegisters ((datum compact).successor s) ρ) φ := by
  have hp := (reproductiveFormulaHolds_prepare_iff s ρ φ).1 h
  exact ⟨sourceView_prepare s ρ, sourceView_prepare _ ρ,
    preparedFormula_reproduction s hp.1 ρ φ hp.2⟩

theorem reproductiveFormulaHolds_prepare_no_promotion {compact : Bool}
    (s : (datum compact).State) (hs : ¬ (datum compact).Admissible s)
    (ρ : ℕ → ℕ) (φ : NFormula) (n : ℕ) :
    ¬ ReproductiveFormulaHolds ((executionDatum compact).orbit n (prepareRegisters s ρ)) φ := by
  rw [reproductiveFormulaHolds_orbit_iff, reproductiveFormulaHolds_prepare_iff]
  exact fun h => hs h.1

/-- Kernel inequality along the source orbit needs the existing valid frame;
the no-promotion statement uses the exact original admission criterion. -/
theorem wrongKernel_reproductiveFormula_no_promotion {compact : Bool}
    (s : (datum compact).State) (hf : ValidFrame s)
    (hk : s.kernelIn ≠ (datum compact).basis) (ρ : ℕ → ℕ) (φ : NFormula) (n : ℕ) :
    ((datum compact).orbit n s).kernelIn ≠ (datum compact).basis ∧
    ¬ ReproductiveFormulaHolds ((executionDatum compact).orbit n (prepareRegisters s ρ)) φ :=
  ⟨((datum compact).orbit_kernelIn_ne_basis_iff s hf n).2 hk,
    reproductiveFormulaHolds_prepare_no_promotion s
      (fun hs => hk ((datum compact).admitted_internal_basis hs)) ρ φ n⟩

/-- The actual stored syntax is decoded and interpreted, with reproduction as
an additional full-state requirement rather than a stored status bit. -/
def ReproductiveStoredFormulaHolds {compact : Bool}
    (t : (executionDatum compact).State) : Prop :=
  (executionDatum compact).Reproduces t ∧ StoredFormulaHolds t

theorem reproductiveStoredFormulaHolds_iff_admissible {compact : Bool}
    (t : (executionDatum compact).State) :
    ReproductiveStoredFormulaHolds t ↔
      (executionDatum compact).Admissible t ∧ StoredFormulaHolds t := by
  rw [ReproductiveStoredFormulaHolds, ← (executionDatum compact).admissible_iff_reproduces]

theorem reproductiveStoredFormulaHolds_packet_iff {compact : Bool}
    (s : (datum compact).State) (ρ : ℕ → ℕ) (φ : NFormula) :
    ReproductiveStoredFormulaHolds (formulaPacket s ρ φ) ↔
      (datum compact).Admissible s ∧ numberFormula ρ φ := by
  rw [reproductiveStoredFormulaHolds_iff_admissible, formulaPacket_admissible_iff,
    storedFormulaHolds_packet_iff]

theorem reproductiveStoredFormulaHolds_event_witness_iff {compact : Bool}
    (t : (executionDatum compact).State) :
    ReproductiveStoredFormulaHolds t ↔
      ∃ u, (executionDatum compact).Event t u ∧ StoredFormulaHolds t ∧ StoredFormulaHolds u := by
  constructor
  · rintro ⟨⟨u, hu⟩, hφ⟩
    exact ⟨u, hu, hφ, (storedFormulaHolds_event_iff t u hu).2 hφ⟩
  · rintro ⟨u, hu, hφ, _⟩
    exact ⟨⟨u, hu⟩, hφ⟩

theorem reproductiveStoredFormulaHolds_successor_iff {compact : Bool}
    (t : (executionDatum compact).State) :
    ReproductiveStoredFormulaHolds ((executionDatum compact).successor t) ↔
      ReproductiveStoredFormulaHolds t := by
  rw [reproductiveStoredFormulaHolds_iff_admissible,
    reproductiveStoredFormulaHolds_iff_admissible,
    (executionDatum compact).successor_admissible_iff]
  constructor
  · rintro ⟨ht, hφ⟩
    exact ⟨ht, (storedFormulaHolds_successor_iff t ht).1 hφ⟩
  · rintro ⟨ht, hφ⟩
    exact ⟨ht, (storedFormulaHolds_successor_iff t ht).2 hφ⟩

theorem reproductiveStoredFormulaHolds_event_iff {compact : Bool}
    (s t : (executionDatum compact).State) (h : (executionDatum compact).Event s t) :
    ReproductiveStoredFormulaHolds t ↔ ReproductiveStoredFormulaHolds s := by
  have hs := ((executionDatum compact).event_endpoints h).1
  have ht := (executionDatum compact).event_output_unique h
    ((executionDatum compact).successor_event hs)
  rw [ht]
  exact reproductiveStoredFormulaHolds_successor_iff s

theorem reproductiveStoredFormulaHolds_orbit_iff {compact : Bool}
    (t : (executionDatum compact).State) (n : ℕ) :
    ReproductiveStoredFormulaHolds ((executionDatum compact).orbit n t) ↔
      ReproductiveStoredFormulaHolds t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [Datum.orbit, Function.iterate_succ_apply'] using
      (reproductiveStoredFormulaHolds_successor_iff
        ((executionDatum compact).orbit n t)).trans ih

theorem reproductiveStoredFormulaHolds_history {compact : Bool}
    (t : (executionDatum compact).State) (h : ReproductiveStoredFormulaHolds t) (n : ℕ) :
    (executionDatum compact).Event ((executionDatum compact).orbit n t)
      ((executionDatum compact).orbit (n + 1) t) ∧
    ReproductiveStoredFormulaHolds ((executionDatum compact).orbit n t) ∧
    ReproductiveStoredFormulaHolds ((executionDatum compact).orbit (n + 1) t) :=
  ⟨(executionDatum compact).orbit_event
      ((reproductiveStoredFormulaHolds_iff_admissible t).1 h).1 n,
    (reproductiveStoredFormulaHolds_orbit_iff t n).2 h,
    (reproductiveStoredFormulaHolds_orbit_iff t (n + 1)).2 h⟩

theorem reproductiveStoredFormulaHolds_packet_no_promotion {compact : Bool}
    (s : (datum compact).State) (hs : ¬ (datum compact).Admissible s)
    (ρ : ℕ → ℕ) (φ : NFormula) (n : ℕ) :
    ¬ ReproductiveStoredFormulaHolds ((executionDatum compact).orbit n (formulaPacket s ρ φ)) := by
  rw [reproductiveStoredFormulaHolds_orbit_iff, reproductiveStoredFormulaHolds_packet_iff]
  exact fun h => hs h.1

/-- The certificate code is valuation entry zero for this packet; the original
valuation is retained in every following entry. No environment is discarded. -/
theorem reproductiveStoredFormulaHolds_traceCertificatePacket_iff {compact : Bool}
    (s : (datum compact).State) (ρ : ℕ → ℕ) (qCode : ℕ) (φ : NFormula) :
    ReproductiveStoredFormulaHolds (traceCertificatePacket s ρ qCode φ) ↔
      (datum compact).Admissible s ∧ numberFormula (fun | 0 => qCode | j + 1 => ρ j) φ :=
  reproductiveStoredFormulaHolds_packet_iff s _ φ

/-- A checked certificate supplies truth at every valuation. It cannot supply
the source admission requirement, which is retained exactly on the right. -/
theorem reproductiveStoredFormulaHolds_checked_packet_iff {compact : Bool}
    (s : (datum compact).State) (ρ : ℕ → ℕ) (qCode : ℕ) (φ : NFormula)
    (h : checkTraceProofCode qCode (encodeNFormula φ) = true) :
    ReproductiveStoredFormulaHolds (traceCertificatePacket s ρ qCode φ) ↔
      (datum compact).Admissible s := by
  rw [reproductiveStoredFormulaHolds_iff_admissible, traceCertificatePacket_admissible_iff]
  exact and_iff_left (traceCertificatePacket_checked s ρ qCode φ h)

/-- Exact coded certificates for instances of the original checker, together
with reproductive standing, are equivalent to original acceptance and source
admission. This does not assert that TraceProof proves the old Gödel sentence. -/
theorem reproductive_checkerInstance_certificate_iff {compact : Bool}
    (s : (datum compact).State) (ρ : ℕ → ℕ) (proofCode formulaCode : ℕ) :
    (∃ qCode, checkTraceProofCode qCode
      (encodeNFormula (checkerInstance proofCode formulaCode)) = true ∧
      ReproductiveStoredFormulaHolds
        (traceCertificatePacket s ρ qCode (checkerInstance proofCode formulaCode))) ↔
      (datum compact).Admissible s ∧ checkNProof proofCode formulaCode = true := by
  constructor
  · rintro ⟨q, hq, hr⟩
    exact ⟨(reproductiveStoredFormulaHolds_checked_packet_iff s ρ q _ hq).1 hr,
      (checkerInstance_codedTrace_iff proofCode formulaCode).1 ⟨q, hq⟩⟩
  · rintro ⟨hs, hp⟩
    obtain ⟨q, hq⟩ := (checkerInstance_codedTrace_iff proofCode formulaCode).2 hp
    exact ⟨q, hq, (reproductiveStoredFormulaHolds_checked_packet_iff s ρ q _ hq).2 hs⟩

/-- The actual source, syntax, certificate and all valuation entries are
retained along the reproductive history of a checked certificate packet. -/
theorem reproductive_traceCertificatePacket_history {compact : Bool}
    (s : (datum compact).State) (hs : (datum compact).Admissible s)
    (ρ : ℕ → ℕ) (qCode : ℕ) (φ : NFormula)
    (h : checkTraceProofCode qCode (encodeNFormula φ) = true) (n : ℕ) :
    sourceView ((executionDatum compact).orbit n (traceCertificatePacket s ρ qCode φ)) =
      (datum compact).orbit n s ∧
    (executionDatum compact).Event
      ((executionDatum compact).orbit n (traceCertificatePacket s ρ qCode φ))
      ((executionDatum compact).orbit (n + 1) (traceCertificatePacket s ρ qCode φ)) ∧
    ReproductiveStoredFormulaHolds
      ((executionDatum compact).orbit n (traceCertificatePacket s ρ qCode φ)) ∧
    (((executionDatum compact).orbit n (traceCertificatePacket s ρ qCode φ)).content (.inr 0) =
      naturalSection compact (encodeNFormula φ)) ∧
    (((executionDatum compact).orbit n (traceCertificatePacket s ρ qCode φ)).content (.inr 1) =
      naturalSection compact qCode) ∧
    (∀ j, ((executionDatum compact).orbit n (traceCertificatePacket s ρ qCode φ)).content
      (.inr (j + 2)) = naturalSection compact (ρ j)) := by
  have hp := (reproductiveStoredFormulaHolds_checked_packet_iff s ρ qCode φ h).2 hs
  have hh := traceCertificatePacket_history s hs ρ qCode φ h n
  refine ⟨?_, hh.1, (reproductiveStoredFormulaHolds_orbit_iff _ n).2 hp, hh.2.2⟩
  rw [traceCertificatePacket, orbit_formulaPacket, sourceView_formulaPacket]

end Drk.Logicality.NativeArithmetic
