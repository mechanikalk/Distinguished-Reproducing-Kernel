import Drk.Papers.Logicality.ArithmeticProofChecking

/-! Whole-state realization of an arithmetic equation together with its explicit
proof object. All original content, the kernel and frame are retained. The
added native sections contain recoverable equation/proof codes, the computed
meanings and their residual. Acceptance is checked, never assumed as a semantic
status field. Full Specification/event correspondence is proved. This realizes
checked equational arithmetic and numerical self-instances, not yet a Godel
sentence with an internally represented unprovability/truth assertion. -/

namespace Drk.Logicality.NativeArithmetic

open Drk.FPL.GlobalReturnSuccessor NativeEquations

noncomputable section

abbrev arithmeticDatum (compact : Bool) : Datum := ⟨compact, ℕ ⊕ Fin 5⟩

def eraseArithmetic {compact : Bool} (p : (arithmeticDatum compact).State) :
    (datum compact).State where
  kernelIn := p.kernelIn
  phase := p.phase
  direction := p.direction
  content := fun i => p.content (.inl i)

/-- No status bit is stored. The residual is calculated in the native carrier. -/
def arithmeticPacket {compact : Bool} (s : (datum compact).State) (e : Equation) (p : AProof) :
    (arithmeticDatum compact).State where
  kernelIn := s.kernelIn
  phase := s.phase
  direction := s.direction
  content := Sum.elim s.content ![
    naturalSection compact (encodeEquation e), naturalSection compact (encodeAProof p),
    denoteA s e.1, denoteA s e.2, arithmeticResidual s e]

theorem eraseArithmetic_packet {compact : Bool} (s : (datum compact).State)
    (e : Equation) (p : AProof) : eraseArithmetic (arithmeticPacket s e p) = s := rfl

theorem arithmeticPacket_admissible_iff {compact : Bool} (s : (datum compact).State)
    (e : Equation) (p : AProof) :
    (arithmeticDatum compact).Admissible (arithmeticPacket s e p) ↔ (datum compact).Admissible s := by
  rw [Datum.admissible_iff, Datum.admissible_iff]
  rfl

theorem arithmeticPacket_equationCode {compact : Bool} (s : (datum compact).State)
    (e : Equation) (p : AProof) :
    readOrigin ((arithmeticPacket s e p).content (.inr 0)) = (encodeEquation e : ℂ) :=
  readOrigin_scalarSection compact _

theorem arithmeticPacket_proofCode {compact : Bool} (s : (datum compact).State)
    (e : Equation) (p : AProof) :
    readOrigin ((arithmeticPacket s e p).content (.inr 1)) = (encodeAProof p : ℂ) :=
  readOrigin_scalarSection compact _

theorem arithmeticPacket_injective (compact : Bool) :
    Function.Injective (fun sep : (datum compact).State × Equation × AProof =>
      arithmeticPacket sep.1 sep.2.1 sep.2.2) := by
  rintro ⟨s, e, p⟩ ⟨t, f, q⟩ h
  have hs : s = t := congrArg eraseArithmetic h
  have he := congrArg (fun w : (arithmeticDatum compact).State => readOrigin (w.content (.inr 0))) h
  have hp := congrArg (fun w : (arithmeticDatum compact).State => readOrigin (w.content (.inr 1))) h
  simp only [arithmeticPacket_equationCode, Nat.cast_inj] at he
  simp only [arithmeticPacket_proofCode, Nat.cast_inj] at hp
  exact Prod.ext hs (Prod.ext (encodeEquation_injective he) (encodeAProof_injective hp))

-- Review role: MAIN | Logicality.NativeArithmetic.successor_arithmeticPacket
theorem successor_arithmeticPacket {compact : Bool} (s : (datum compact).State)
    (e : Equation) (p : AProof) :
    (arithmeticDatum compact).successor (arithmeticPacket s e p) =
      arithmeticPacket ((datum compact).successor s) e p := by
  suffices hc : ((arithmeticDatum compact).successor (arithmeticPacket s e p)).content =
      (arithmeticPacket ((datum compact).successor s) e p).content by
    exact congrArg (fun c => Drk.FPL.GlobalReturnSuccessor.State.mk
      ((datum compact).successor s).kernelIn s.phase
      ((datum compact).successor s).direction c) hc
  funext i
  cases i with
  | inl n => rfl
  | inr j =>
    fin_cases j
    · exact sectionMap_scalarSection compact _ _
    · exact sectionMap_scalarSection compact _ _
    · exact (denoteA_successor s e.1).symm
    · exact (denoteA_successor s e.2).symm
    · change sectionMap compact (stateGenerator s) (arithmeticResidual s e) =
        arithmeticResidual ((datum compact).successor s) e
      simp only [arithmeticResidual, denoteA_successor, map_sub]

/-- Event still means every clause of the same complete Specification. -/
-- Review role: MAIN | Logicality.NativeArithmetic.arithmeticPacket_event_iff
theorem arithmeticPacket_event_iff {compact : Bool} (s t : (datum compact).State)
    (e : Equation) (p : AProof) :
    (arithmeticDatum compact).Event (arithmeticPacket s e p) (arithmeticPacket t e p) ↔
      (datum compact).Event s t := by
  constructor
  · intro h
    have hs := (arithmeticPacket_admissible_iff s e p).mp
      ((arithmeticDatum compact).event_endpoints h).1
    have hu := (arithmeticDatum compact).event_output_unique h
      ((arithmeticDatum compact).successor_event ((arithmeticPacket_admissible_iff s e p).mpr hs))
    rw [successor_arithmeticPacket] at hu
    have ht : t = (datum compact).successor s := congrArg eraseArithmetic hu
    rw [ht]
    exact (datum compact).successor_event hs
  · intro h
    have hs := (datum compact).event_endpoints h
    have ht := (datum compact).event_output_unique h ((datum compact).successor_event hs.1)
    rw [ht, ← successor_arithmeticPacket]
    exact (arithmeticDatum compact).successor_event ((arithmeticPacket_admissible_iff s e p).mpr hs.1)

theorem orbit_arithmeticPacket {compact : Bool} (s : (datum compact).State)
    (e : Equation) (p : AProof) (n : ℕ) :
    (arithmeticDatum compact).orbit n (arithmeticPacket s e p) =
      arithmeticPacket ((datum compact).orbit n s) e p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Datum.orbit, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, successor_arithmeticPacket]

theorem arithmeticPacket_truth_iff {compact : Bool} (s : (datum compact).State)
    (e : Equation) (p : AProof) :
    (arithmeticPacket s e p).content (.inr 4) = 0 ↔ ArithmeticHolds s e :=
  (arithmeticHolds_iff_residual_zero s e).symm

/-- An accepted explicit arithmetic proof has a zero native truth residual in
its full representation. This is derived from rule checking and native meanings. -/
theorem checked_arithmeticPacket_truth {compact : Bool} (s : (datum compact).State)
    (e : Equation) (p : AProof)
    (h : checkArithmeticProof (encodeAProof p) (encodeEquation e) = true) :
    (arithmeticPacket s e p).content (.inr 4) = 0 :=
  (arithmeticPacket_truth_iff s e p).mpr
    (inferAProof_sound compact p e ((checkArithmeticProof_encode p e).mp h) s)

/-- Whole reproduction AND the checked conclusion are certified together.
Admission is still the original full datum, not proof-checker acceptance. -/
-- Review role: MAIN | Logicality.NativeArithmetic.checked_arithmetic_reproduction
theorem checked_arithmetic_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (e : Equation) (p : AProof)
    (h : checkArithmeticProof (encodeAProof p) (encodeEquation e) = true) :
    (arithmeticDatum compact).Event (arithmeticPacket s e p)
      (arithmeticPacket ((datum compact).successor s) e p) ∧
      (arithmeticPacket s e p).content (.inr 4) = 0 ∧
      (arithmeticPacket ((datum compact).successor s) e p).content (.inr 4) = 0 := by
  exact ⟨(arithmeticPacket_event_iff _ _ e p).mpr ((datum compact).successor_event hs),
    checked_arithmeticPacket_truth s e p h,
    checked_arithmeticPacket_truth ((datum compact).successor s) e p h⟩

/-- Raw accepted numerical codes produce a fully specified native witness with
its derived truth residual. Neither decoding nor native soundness is a premise. -/
theorem checkedCode_reproductiveWitness {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (pCode eCode : ℕ)
    (h : checkArithmeticProof pCode eCode = true) :
    ∃ p e, decodeAProof pCode = some p ∧ decodeEquation eCode = some e ∧
      (arithmeticDatum compact).Event (arithmeticPacket s e p)
        (arithmeticPacket ((datum compact).successor s) e p) ∧
      (arithmeticPacket s e p).content (.inr 4) = 0 := by
  obtain ⟨p, e, hp, he, hi⟩ := (checkArithmeticProof_iff pCode eCode).mp h
  have hw := checked_arithmetic_reproduction s hs e p ((checkArithmeticProof_encode p e).mpr hi)
  exact ⟨p, e, hp, he, hw.1, hw.2.1⟩

theorem checked_arithmetic_history {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (e : Equation) (p : AProof)
    (h : checkArithmeticProof (encodeAProof p) (encodeEquation e) = true) (n : ℕ) :
    (arithmeticDatum compact).Event
      ((arithmeticDatum compact).orbit n (arithmeticPacket s e p))
      ((arithmeticDatum compact).orbit (n + 1) (arithmeticPacket s e p)) ∧
      (((arithmeticDatum compact).orbit n (arithmeticPacket s e p)).content (.inr 4) = 0) := by
  constructor
  · exact (arithmeticDatum compact).orbit_event ((arithmeticPacket_admissible_iff s e p).mpr hs) n
  · rw [orbit_arithmeticPacket]
    exact checked_arithmeticPacket_truth _ e p h

/-- A self-numeral substitution carries its transformed proof through the full
reproductive event. No unprovability or self-authority claim is inferred. -/
theorem checked_selfInstance_reproduction {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (e : Equation) (p : AProof)
    (h : checkArithmeticProof (encodeAProof p) (encodeEquation e) = true) :
    let q := AProof.inst 0 (.lit (encodeEquation e)) p
    (arithmeticDatum compact).Event (arithmeticPacket s (selfInstance e) q)
      (arithmeticPacket ((datum compact).successor s) (selfInstance e) q) ∧
      (arithmeticPacket s (selfInstance e) q).content (.inr 4) = 0 := by
  have hc := checked_arithmetic_reproduction s hs (selfInstance e)
    (.inst 0 (.lit (encodeEquation e)) p) (checked_selfInstance p e h)
  exact ⟨hc.1, hc.2.1⟩

end
end Drk.Logicality.NativeArithmetic
