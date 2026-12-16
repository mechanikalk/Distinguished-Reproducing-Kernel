import Concise.NativeGeometryMembership
import Concise.NativeQuadranceMeaning

/-! An actual solution member for the full universally quantified geometric
quadrance/spread identity, including its domain. This is geometric syntax,
not an arithmetic sentence about coefficients or checker acceptance. -/
noncomputable section
namespace Concise.NativeQuadranceMembership
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeGeometryCore NativeGeometryCodecs NativeGeometryPacket NativeGeometryMembership
open HermitianCycles

def formula (compact : Bool) : Formula := NativeQuadranceCore.sentence compact
def code (compact : Bool) : Nat := encodeProof (NativeQuadranceCore.proof compact)

theorem code_accepted (compact : Bool) : checkCode (code compact) (encodeFormula (formula compact)) = true :=
  (checkCode_encoded (NativeQuadranceCore.proof compact) (NativeQuadranceCore.sentence compact)).trans
    (NativeQuadranceCore.accepted compact)

/-- Any accepted raw proof code for the full sentence yields its complete
geometric content. No distinguished certificate is used by this implication. -/
theorem full_statement_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q (formula compact)) :
    ∀ x p : Homogeneous, QuadranceSpread.PairDomain compact x p →
      QuadranceSpread.quadrance compact x p + QuadranceSpread.pointLineSpread compact x p = 1 :=
  (NativeQuadranceMeaning.sentence_iff compact).1 (member_sound h)

theorem native_statement_of_member {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} (h : Member s ρ q (formula compact)) :
    NativeGeometryInterpretation.NativeFormula
      (valuationView (packet s ρ q (encodeFormula (formula compact)))) (formula compact) :=
  member_native h

theorem solution_member (compact : Bool) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, Member s ρ (code compact) (formula compact) :=
  member_exists compact ρ (code compact) (formula compact) (code_accepted compact)

/-- The whole stored quantified sentence reproduces throughout the original
packet orbit, together with the same proof code and every scalar register. -/
theorem solution_member_history (compact : Bool) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, Member s ρ (code compact) (formula compact) ∧
      ∀ n : Nat,
        ReproductiveGeometryHolds ((executionDatum compact).orbit n
          (packet s ρ (code compact) (encodeFormula (formula compact)))) ∧
        NativeGeometryInterpretation.NativeFormula
          (valuationView ((executionDatum compact).orbit n
            (packet s ρ (code compact) (encodeFormula (formula compact))))) (formula compact) ∧
        (∀ x p : Homogeneous, QuadranceSpread.PairDomain compact x p →
          QuadranceSpread.quadrance compact x p + QuadranceSpread.pointLineSpread compact x p = 1) := by
  obtain ⟨s, h⟩ := solution_member compact ρ
  refine ⟨s, h, fun n => ?_⟩
  refine ⟨(member_history h n).2.2.1, ?_, full_statement_of_member (member_at h n)⟩
  rw [orbit_packet]
  exact native_statement_of_member (member_at h n)

end Concise.NativeQuadranceMembership
