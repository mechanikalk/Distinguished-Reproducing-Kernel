import Drk.Papers.Logicality.NativeCoding

/-! Represent the native equational fragment INSIDE the existing full states.
Every original content section is retained. Four further native sections carry
a recoverable syntax code, the two meanings and their equality residual. The
code is not used as a truth oracle: meanings are calculated from native content,
and the executable checker has a separately proved native adequacy theorem.
The representation is a map into the full domain, never a new admission filter.
-/

noncomputable section
namespace Drk.Logicality.NativeEquations

open Drk.FPL.GlobalReturnSuccessor Drk.FPL.KernelSectionTransport

abbrev packetDatum (compact : Bool) : Datum := ⟨compact, ℕ ⊕ Fin 4⟩

/-- Forget only the four computed annotation slots. -/
def erase {compact : Bool} (p : (packetDatum compact).State) : (datum compact).State where
  kernelIn := p.kernelIn
  phase := p.phase
  direction := p.direction
  content := fun i => p.content (.inl i)

/-- Same kernel and frame, all original sections, and four derived sections.
There is no supplied semantic valuation, status bit or proof-status field. -/
def pack {compact : Bool} (s : (datum compact).State) (e : Sentence) :
    (packetDatum compact).State where
  kernelIn := s.kernelIn
  phase := s.phase
  direction := s.direction
  content := Sum.elim s.content ![
    (encodeSentence e : ℂ) • originSection compact,
    denote s e.1, denote s e.2, residual s e]

theorem erase_pack {compact : Bool} (s : (datum compact).State) (e : Sentence) :
    erase (pack s e) = s := rfl

theorem pack_admissible_iff {compact : Bool} (s : (datum compact).State) (e : Sentence) :
    (packetDatum compact).Admissible (pack s e) ↔ (datum compact).Admissible s := by
  rw [Datum.admissible_iff, Datum.admissible_iff]
  rfl

/-- The code is recoverable as its exact integer scalar, not collapsed into
its truth residual. Different syntax remains distinguishable. -/
theorem pack_code {compact : Bool} (s : (datum compact).State) (e : Sentence) :
    ((pack s e).content (.inr 0) : Section) 0 = (encodeSentence e : ℂ) := by
  change (encodeSentence e : ℂ) * ((originSection compact : Section) 0) = _
  rw [originSection_apply, mul_one]

theorem pack_injective (compact : Bool) :
    Function.Injective (fun se : (datum compact).State × Sentence => pack se.1 se.2) := by
  rintro ⟨s, e⟩ ⟨t, f⟩ h
  have hs : s = t := congrArg erase h
  have hc := congrArg (fun p : (packetDatum compact).State =>
    (p.content (.inr 0) : Section) 0) h
  simp only [pack_code, Nat.cast_inj] at hc
  exact Prod.ext hs (encodeSentence_injective hc)

/-- The code section is a native constant section; actual pullback fixes it. -/
theorem sectionMap_origin (compact : Bool) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    sectionMap compact U (originSection compact) = originSection compact := by
  apply Subtype.ext
  funext z
  change (originSection compact : Section) (U.conjTranspose.mulVec z) = _
  rw [originSection_apply, originSection_apply]

/-- The whole interpreted packet commutes with the actual successor, on ALL
candidate inputs. No arbitrary action or truth-preservation premise is supplied. -/
-- Review role: MAIN | Logicality.NativeEquations.successor_pack
theorem successor_pack {compact : Bool} (s : (datum compact).State) (e : Sentence) :
    (packetDatum compact).successor (pack s e) = pack ((datum compact).successor s) e := by
  suffices hc : ((packetDatum compact).successor (pack s e)).content =
      (pack ((datum compact).successor s) e).content by
    exact congrArg (fun c => Drk.FPL.GlobalReturnSuccessor.State.mk
      ((datum compact).successor s).kernelIn s.phase
      ((datum compact).successor s).direction c) hc
  funext i
  cases i with
  | inl n => rfl
  | inr j =>
      fin_cases j
      · change sectionMap compact (stateGenerator s)
          ((encodeSentence e : ℂ) • originSection compact) = _
        rw [map_smul, sectionMap_origin]
        rfl
      · exact (denote_successor s e.1).symm
      · exact (denote_successor s e.2).symm
      · exact (residual_successor s e).symm

/-- A represented event is exactly the original FULL specified event, including
all companions, kernels, frame coordinates and every section expansion. -/
-- Review role: MAIN | Logicality.NativeEquations.pack_event_iff
theorem pack_event_iff {compact : Bool} (s t : (datum compact).State) (e : Sentence) :
    (packetDatum compact).Event (pack s e) (pack t e) ↔ (datum compact).Event s t := by
  constructor
  · intro h
    have hs := (pack_admissible_iff s e).mp ((packetDatum compact).event_endpoints h).1
    have hu := (packetDatum compact).event_output_unique h
      ((packetDatum compact).successor_event ((pack_admissible_iff s e).mpr hs))
    rw [successor_pack] at hu
    have ht : t = (datum compact).successor s := congrArg erase hu
    rw [ht]
    exact (datum compact).successor_event hs
  · intro h
    have hs := (datum compact).event_endpoints h
    have ht := (datum compact).event_output_unique h ((datum compact).successor_event hs.1)
    rw [ht, ← successor_pack]
    exact (packetDatum compact).successor_event ((pack_admissible_iff s e).mpr hs.1)

theorem orbit_pack {compact : Bool} (s : (datum compact).State) (e : Sentence) (n : ℕ) :
    (packetDatum compact).orbit n (pack s e) = pack ((datum compact).orbit n s) e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Datum.orbit, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, successor_pack]

/-- Internal truth readout is zero of the represented native residual section. -/
theorem stored_truth_iff {compact : Bool} (s : (datum compact).State) (e : Sentence) :
    (pack s e).content (.inr 3) = 0 ↔ Holds s e :=
  (holds_iff_residual_zero s e).symm

/-- A compiled code is accepted exactly when its represented residual vanishes
throughout the SAME full selected family. This is fragment-specific adequacy. -/
-- Review role: MAIN | Logicality.NativeEquations.checkCode_iff_stored_truth
theorem checkCode_iff_stored_truth (compact : Bool) (e : Sentence) :
    checkCode (encodeSentence e) = true ↔
      ∀ s : (datum compact).State, (datum compact).Admissible s →
        (pack s e).content (.inr 3) = 0 := by
  rw [checkCode_encodeSentence, check_iff_valid compact]
  exact forall_congr' (fun s => imp_congr_right (fun _ => (stored_truth_iff s e).symm))

theorem orbit_code {compact : Bool} (s : (datum compact).State) (e : Sentence) (n : ℕ) :
    (((packetDatum compact).orbit n (pack s e)).content (.inr 0) : Section) 0 =
      (encodeSentence e : ℂ) := by
  rw [orbit_pack, pack_code]

/-- Meaning and truth remain tied to the same whole-state history. -/
theorem orbit_stored_truth_iff {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (e : Sentence) (n : ℕ) :
    ((packetDatum compact).orbit n (pack s e)).content (.inr 3) = 0 ↔ Holds s e := by
  rw [orbit_pack, stored_truth_iff, holds_orbit_iff s hs]

end Drk.Logicality.NativeEquations
