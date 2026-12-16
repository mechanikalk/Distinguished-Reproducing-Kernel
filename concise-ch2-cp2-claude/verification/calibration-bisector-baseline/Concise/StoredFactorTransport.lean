import Concise.CarriedTransport
import Concise.CarriedCertificate

/-!
Canonical carried factor values read from the actual valuation register sections.
Their readout is the existing readOrigin of the full stored section. Packet
identification with Nat-cast values is a theorem using the actual stored
naturalSection, not the definition of the assignment. This retains the existing
Nat/complex/section substrate; it is not a new derivation of that substrate.
The assignment and its product are moved by the same actual homogeneous event.
-/

noncomputable section
namespace Concise.StoredFactorTransport

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open SolutionMembership

variable {compact : Bool}

/-- Canonical factors come from actual stored section readouts. -/
def registerValues (s : State compact (Nat ⊕ Nat))
    (hs : GluedAdmitted compact (Nat ⊕ Nat) s) (j : Nat) : CarriedInterpretation.Point s hs :=
  CarriedInterpretation.ofComplex s hs (readOrigin (s.content (.inr (j + 2))))

theorem registerValues_readout (s : State compact (Nat ⊕ Nat))
    (hs : GluedAdmitted compact (Nat ⊕ Nat) s) (j : Nat) :
    CarriedInterpretation.readout s hs (registerValues s hs j) =
      readOrigin (s.content (.inr (j + 2))) :=
  CarriedInterpretation.readout_ofComplex s hs _

/-- Actual section transport fixes its value at the chart origin. -/
theorem readOrigin_next (s : State compact (Nat ⊕ Nat)) (j : Nat ⊕ Nat) :
    readOrigin ((LogicTransport.next s).content j) = readOrigin (s.content j) := by
  change readOrigin (sectionMap compact (sharedReturn s.phase s.direction) (s.content j)) = _
  exact readOrigin_sectionMap compact _ _

theorem move_registerValue (s : State compact (Nat ⊕ Nat))
    (hs : GluedAdmitted compact (Nat ⊕ Nat) s) (j : Nat) :
    CarriedTransport.move s hs (registerValues s hs j) =
      registerValues (LogicTransport.next s) (LogicTransport.next_admitted hs) j := by
  unfold registerValues
  rw [CarriedTransport.move_ofComplex, readOrigin_next]

theorem move_registerValues (s : State compact (Nat ⊕ Nat))
    (hs : GluedAdmitted compact (Nat ⊕ Nat) s) :
    CarriedTransport.moveValues s hs (registerValues s hs) =
      registerValues (LogicTransport.next s) (LogicTransport.next_admitted hs) := by
  funext j
  exact move_registerValue s hs j

variable {source : (datum compact).State} {ρ : Nat → Nat} {code : Nat} {φ : NFormula}

/-- Membership determines the actual packet and its admitted frame. -/
def packetValues (h : ProofMember source ρ code φ) : Nat → CarriedCertificate.PacketPoint h :=
  registerValues (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)

theorem packetValues_eq_nat (h : ProofMember source ρ code φ) (j : Nat) :
    packetValues h j = CarriedInterpretation.ofComplex (CarriedCertificate.packetState h)
      (CarriedCertificate.packet_admitted h) (ρ j : ℂ) := by
  unfold packetValues registerValues
  congr 1
  change readOrigin ((traceCertificatePacket source ρ code φ).content (.inr (j + 2))) = _
  rw [traceCertificatePacket_valuation]
  exact readOrigin_scalarSection compact (ρ j : ℂ)

theorem packetValues_readout (h : ProofMember source ρ code φ) (j : Nat) :
    CarriedInterpretation.readout (CarriedCertificate.packetState h)
      (CarriedCertificate.packet_admitted h) (packetValues h j) = (ρ j : ℂ) := by
  rw [packetValues_eq_nat, CarriedInterpretation.readout_ofComplex]

/-- This specializes the generic accepted-code theorem to factors actually
read from the stored valuation sections. -/
theorem packet_product (p q : ProductCertificateCore.Word)
    (h : ProofMember source ρ code (ProductSolution.formula p q)) :
    ProductCertificateCore.evaluate (CarriedCertificate.packetInterpretation h) (packetValues h) p =
      ProductCertificateCore.evaluate (CarriedCertificate.packetInterpretation h) (packetValues h) q :=
  CarriedCertificate.product_of_member p q h (packetValues h)

/-- Both factor values and their evaluated product are moved by the actual
same event; the new factors equal its actual successor register readouts. -/
theorem packet_product_next (p q : ProductCertificateCore.Word)
    (h : ProofMember source ρ code (ProductSolution.formula p q)) :
    let t := CarriedCertificate.packetState h
    let ht := CarriedCertificate.packet_admitted h
    ProductCertificateCore.evaluate
        (CarriedInterpretation.interpretation (LogicTransport.next t) (LogicTransport.next_admitted ht))
        (registerValues (LogicTransport.next t) (LogicTransport.next_admitted ht)) p =
      ProductCertificateCore.evaluate
        (CarriedInterpretation.interpretation (LogicTransport.next t) (LogicTransport.next_admitted ht))
        (registerValues (LogicTransport.next t) (LogicTransport.next_admitted ht)) q := by
  dsimp
  rw [← move_registerValues, ← CarriedTransport.move_evaluate, ← CarriedTransport.move_evaluate]
  exact congrArg (CarriedTransport.move (CarriedCertificate.packetState h)
    (CarriedCertificate.packet_admitted h)) (packet_product p q h)

/-- At every original packet orbit point, these are the very same stored
valuation entries; the exact orbit identification is supplied alongside it. -/
theorem packet_register_history (h : ProofMember source ρ code φ) (n j : Nat) :
    CarriedCertificate.packetState (CarriedCertificate.member_at h n) =
        (executionDatum compact).orbit n (CarriedCertificate.packetState h) ∧
      CarriedInterpretation.readout
        (CarriedCertificate.packetState (CarriedCertificate.member_at h n))
        (CarriedCertificate.packet_admitted (CarriedCertificate.member_at h n))
        (packetValues (CarriedCertificate.member_at h n) j) = (ρ j : ℂ) :=
  ⟨CarriedCertificate.packet_at_eq_orbit h n, packetValues_readout (CarriedCertificate.member_at h n) j⟩

end Concise.StoredFactorTransport
