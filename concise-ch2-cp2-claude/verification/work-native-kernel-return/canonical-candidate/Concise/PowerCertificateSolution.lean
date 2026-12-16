import Concise.PowerCertificateSemantics
import Concise.StoredFactorTransport

/-!
One actual proof member for each finite exponent plan, with exact stored-register
origin readout and original execution history. The exponent n is an external Nat
parameter selecting a finite closed coefficient sentence, not a quantified power
operator in native syntax. No native induction or universal geometric theorem
is asserted. All n≥0, including n=0 and zero input, are covered; negative,
fractional and complex exponents are outside this scheme.

The separate pointPower data wrapper iterates the existing actual carried
multiplication. Generic accepted-code correctness is proved on the literal
checkedRepresentative first, without invoking that wrapper's old law proofs.
-/
noncomputable section
namespace Concise.PowerCertificateSolution
open ProjectiveArithmetic ProjectiveArithmetic.Construction
open PowerCertificateSemantics
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open SolutionMembership

variable {compact : Bool} {Index : Type*}

/-- Iteration of the actual carried quotient multiplication, not scalar powers. -/
def pointPower (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (p : CarriedInterpretation.Point s hs) : Nat → CarriedInterpretation.Point s hs
  | 0 => CarriedInterpretation.one s hs
  | n + 1 => CarriedInterpretation.mul s hs (pointPower s hs p n) p

theorem representativePower_classOf
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (p : CarriedInterpretation.Representative s hs) (n : Nat) :
    CarriedInterpretation.classOf s hs (representativePower s hs p n) =
      pointPower s hs (CarriedInterpretation.classOf s hs p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [representativePower, ← CarriedInterpretation.mul_classOf, ih]
    rfl

/-- Literal data identity, separate from the generic semantic proof route. -/
theorem checked_pointPower
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x : ℂ) (n : Nat)
    (h : CubicCheckerCore.Holds (PowerCertificateCore.formula n)) :
    CarriedInterpretation.classOf s hs (checkedRepresentative s hs x n h) =
      pointPower s hs
        (CarriedInterpretation.classOf s hs (CarriedInterpretation.fromNumber s hs
          ⟨numberPoint x, by simp [numberPoint]⟩)) n := by
  rw [← representativePower_classOf]
  congr 1
  apply Subtype.ext
  exact representativePower_data s hs (CarriedInterpretation.fromNumber s hs
    ⟨numberPoint x, by simp [numberPoint]⟩) n

variable {source : (datum compact).State} {ρ : Nat → Nat} {q n : Nat}

def storedCoordinate (h : ProofMember source ρ q (formula n)) (j : Nat) : ℂ :=
  CarriedInterpretation.readout (CarriedCertificate.packetState h)
    (CarriedCertificate.packet_admitted h) (StoredFactorTransport.packetValues h j)

theorem stored_origin (h : ProofMember source ρ q (formula n)) (j : Nat) :
    storedCoordinate h j = readOrigin ((CarriedCertificate.packetState h).content (.inr (j + 2))) :=
  StoredFactorTransport.registerValues_readout _ _ j

theorem stored_nat (h : ProofMember source ρ q (formula n)) (j : Nat) :
    storedCoordinate h j = (ρ j : ℂ) := StoredFactorTransport.packetValues_readout h j

theorem stored_section (h : ProofMember source ρ q (formula n)) (j : Nat) :
    (CarriedCertificate.packetState h).content (.inr (j + 2)) = naturalSection compact (ρ j) :=
  traceCertificatePacket_valuation source ρ q (formula n) j

/-- The canonical input representative is the actual stored carried number. -/
theorem stored_point_class (h : ProofMember source ρ q (formula n)) (j : Nat) :
    CarriedInterpretation.classOf (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
      (CarriedInterpretation.fromNumber (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
        ⟨numberPoint (storedCoordinate h j), by simp [numberPoint]⟩) =
      StoredFactorTransport.packetValues h j := by
  apply CarriedInterpretation.readout_injective
    (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
  rw [CarriedInterpretation.readout_classOf, CarriedInterpretation.toNumber_fromNumber]
  simp only [readout, numberPoint, Matrix.cons_val_zero, Matrix.cons_val_one, div_one]
  rfl

/-- Generic accepted-code semantics for the constructed carried number point. -/
theorem power_of_member (h : ProofMember source ρ q (formula n)) (j : Nat) :
    CarriedInterpretation.readout (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
      (CarriedInterpretation.classOf (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
        (checkedRepresentative (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
          (storedCoordinate h j) n (formula_of_accepted n q (SolutionMembership.proofMember_checked h)))) = (ρ j : ℂ) ^ n := by
  rw [checkedRepresentative_readout, stored_nat]

/-- The separate data comparison identifies this same constructed point with
iteration of the existing multiplication on the actual stored register point. -/
theorem power_member_data (h : ProofMember source ρ q (formula n)) (j : Nat) :
    CarriedInterpretation.classOf (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
      (checkedRepresentative (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
        (storedCoordinate h j) n (formula_of_accepted n q (SolutionMembership.proofMember_checked h))) =
      pointPower (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
        (StoredFactorTransport.packetValues h j) n := by
  rw [checked_pointPower, stored_point_class]

def HistoryPower (h : ProofMember source ρ q (formula n)) (t j : Nat) : Prop :=
  let ht := CarriedCertificate.member_at h t
  CarriedCertificate.packetState ht = (executionDatum compact).orbit t (CarriedCertificate.packetState h) ∧
    (CarriedCertificate.packetState ht).content (.inr (j + 2)) = naturalSection compact (ρ j) ∧
    storedCoordinate ht j = readOrigin ((CarriedCertificate.packetState ht).content (.inr (j + 2))) ∧
    storedCoordinate ht j = (ρ j : ℂ) ∧
    CarriedInterpretation.readout (CarriedCertificate.packetState ht) (CarriedCertificate.packet_admitted ht)
      (CarriedInterpretation.classOf (CarriedCertificate.packetState ht) (CarriedCertificate.packet_admitted ht)
        (checkedRepresentative (CarriedCertificate.packetState ht) (CarriedCertificate.packet_admitted ht)
          (storedCoordinate ht j) n (formula_of_accepted n q (SolutionMembership.proofMember_checked ht)))) = (ρ j : ℂ) ^ n

theorem power_in_history (h : ProofMember source ρ q (formula n)) (t j : Nat) : HistoryPower h t j :=
  ⟨CarriedCertificate.packet_at_eq_orbit h t, stored_section (CarriedCertificate.member_at h t) j,
    stored_origin (CarriedCertificate.member_at h t) j, stored_nat (CarriedCertificate.member_at h t) j,
    power_of_member (CarriedCertificate.member_at h t) j⟩

theorem solution_member (compact : Bool) (ρ : Nat → Nat) (n : Nat) :
    ∃ source : (datum compact).State, ProofMember source ρ (code n) (formula n) := by
  obtain ⟨source, hs⟩ := (datum compact).nonempty
  exact ⟨source, (proofMember_iff _ _ _ _).2 ⟨hs, code_accepted n⟩⟩

theorem solution_member_history (compact : Bool) (ρ : Nat → Nat) (n : Nat) :
    ∃ (source : (datum compact).State) (h : ProofMember source ρ (code n) (formula n)),
      Geometry.History (traceCertificatePacket source ρ (code n) (formula n))
        ((fun t => (executionDatum compact).orbit t (traceCertificatePacket source ρ (code n) (formula n))),
          fun _ => (Geometry.solution (Nat ⊕ Nat)).val.1 compact) ∧
      ∀ t j, HistoryPower h t j := by
  obtain ⟨source, h⟩ := solution_member compact ρ n
  exact ⟨source, h, MemberGeometry.packet_history h, fun t j => power_in_history h t j⟩

end Concise.PowerCertificateSolution
