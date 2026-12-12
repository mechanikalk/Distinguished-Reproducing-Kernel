import Concise.ConstructiveSoundness
import Concise.ConstructiveFormulaRoundtrip

/-! Numeric soundness for a designated formula, using the actual structural
decoder and its direct encoding inverse. The legacy acceptance interface is
retained separately for callers whose public hypotheses still use it. No
geometric reproduction or semantic assumption is added to either theorem. -/
namespace Concise.ConstructiveCertifiedSoundness
open Drk.Logicality.NativeArithmetic

/-- Every accepted code for the exact encoded formula proves its numeric
meaning at every valuation. There is no closedness or fragment restriction. -/
theorem encoded_sound (q : Nat) (φ : NFormula)
    (h : ConstructiveCodecs.checkTraceProofCode q (encodeNFormula φ) = true)
    (ρ : Nat → Nat) : numberFormula ρ φ :=
  ConstructiveSoundness.raw_sound q (encodeNFormula φ) φ
    (ConstructiveRoundtrip.decodeNFormula_encode φ) h ρ

/-- Preserve the exact legacy acceptance hypothesis while obtaining truth
through the new soundness proof. This compatibility interface retains the
legacy checker's own foundational dependencies. -/
theorem legacy_checked_sound (q : Nat) (φ : NFormula)
    (h : checkTraceProofCode q (encodeNFormula φ) = true)
    (ρ : Nat → Nat) : numberFormula ρ φ :=
  encoded_sound q φ
    ((ConstructiveCodecs.checkTraceProofCode_eq q (encodeNFormula φ)).trans h) ρ

end Concise.ConstructiveCertifiedSoundness
