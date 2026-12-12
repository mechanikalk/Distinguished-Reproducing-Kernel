import Concise.NativeQuadranceMembership
import Concise.GeometricNormalization
import Concise.Geometry

/-! The new geometric proof member interpreted in its own admitted packet
frame. Scalar binders cover the entire carried number line. The same original
geometric solution supplies the packet's actual event and complete history. -/
noncomputable section
namespace Concise.NativeGeometryCarried
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Drk.FPL.GlobalReturnSuccessor
open NativeGeometryCore NativeGeometryCodecs NativeGeometryPacket NativeGeometryMembership
open HermitianCycles

variable {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
variable {q : Nat} {f : Formula}

def packetState (_h : Member s ρ q f) : (executionDatum compact).State :=
  packet s ρ q (encodeFormula f)

theorem packet_admitted (h : Member s ρ q f) :
    Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact (Nat ⊕ Nat) (packetState h) :=
  ((executionDatum compact).admissible_iff _).1
    ((packet_admissible_iff s ρ q (encodeFormula f)).2 ((member_iff s ρ q f).1 h).1)

abbrev PacketPoint (h : Member s ρ q f) :=
  CarriedInterpretation.Point (packetState h) (packet_admitted h)

/-- Every actual carried number point has its native scalar section, and every
scalar section arises this way. The binder is not restricted to numerals. -/
theorem scalar_sections_iff_points (h : Member s ρ q f) (v : sectionSpan compact) :
    NativeGeometryInterpretation.ScalarSection v ↔
      ∃ p : PacketPoint h, v = scalarSection compact
        (CarriedInterpretation.readout (packetState h) (packet_admitted h) p) := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨CarriedInterpretation.ofComplex (packetState h) (packet_admitted h) c, ?_⟩
    rw [CarriedInterpretation.readout_ofComplex]
  · rintro ⟨p, hp⟩
    exact ⟨_, hp⟩

theorem all_carried_points (h : Member s ρ q f) (t : (executionDatum compact).State)
    (i : Nat) (g : Formula) :
    NativeGeometryInterpretation.NativeFormula t (.all i g) ↔
      ∀ p : PacketPoint h, NativeGeometryInterpretation.NativeFormula
        (writeNative t i (scalarSection compact
          (CarriedInterpretation.readout (packetState h) (packet_admitted h) p))) g := by
  rw [NativeGeometryInterpretation.all_scalar_sections]
  constructor
  · intro ht p
    exact ht _
  · intro ht c
    have hp := ht (CarriedInterpretation.ofComplex (packetState h) (packet_admitted h) c)
    simpa only [CarriedInterpretation.readout_ofComplex] using hp

/-- The full native checked sentence holds between actual incidence-constructed
number points in the same packet that carries its proof code. -/
theorem quadrance_spread_of_member
    (h : Member s ρ q (NativeQuadranceMembership.formula compact))
    (x p : Homogeneous) (hd : QuadranceSpread.PairDomain compact x p) :
    CarriedInterpretation.add (packetState h) (packet_admitted h)
      (GeometricNormalization.quadrance (packetState h) (packet_admitted h) x p hd)
      (GeometricNormalization.pointLineSpread (packetState h) (packet_admitted h) x p hd) =
        CarriedInterpretation.one (packetState h) (packet_admitted h) := by
  apply CarriedInterpretation.readout_injective (packetState h) (packet_admitted h)
  rw [CarriedInterpretation.readout_add, GeometricNormalization.readout_quadrance,
    GeometricNormalization.readout_pointLineSpread, CarriedInterpretation.readout_one]
  exact NativeQuadranceMembership.full_statement_of_member h x p hd

theorem packet_at_eq_orbit (h : Member s ρ q f) (n : Nat) :
    packetState (member_at h n) = (executionDatum compact).orbit n (packetState h) :=
  (orbit_packet s ρ q (encodeFormula f) n).symm

def packetInput (h : Member s ρ q f) :=
  (⟨packetState h, packet_admitted h⟩ :
    {t : (executionDatum compact).State //
      Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact (Nat ⊕ Nat) t})

theorem packet_output (h : Member s ρ q f) :
    ((Geometry.solution (Nat ⊕ Nat)).val.1 compact,
      (Geometry.solution (Nat ⊕ Nat)).val.2 compact (packetInput h)) =
      ((executionDatum compact).basis, packet ((datum compact).successor s) ρ q (encodeFormula f)) := by
  change ((executionDatum compact).basis,
    (executionDatum compact).successor (packet s ρ q (encodeFormula f))) = _
  exact congrArg (fun t => ((executionDatum compact).basis, t))
    (successor_packet s ρ q (encodeFormula f))

theorem packet_history (h : Member s ρ q f) :
    Geometry.History (packetState h)
      ((fun n => (executionDatum compact).orbit n (packetState h)),
        fun _ => (Geometry.solution (Nat ⊕ Nat)).val.1 compact) :=
  ⟨rfl, fun n => (member_history h n).2.1⟩

theorem quadrance_spread_in_history
    (h : Member s ρ q (NativeQuadranceMembership.formula compact))
    (n : Nat) (x p : Homogeneous) (hd : QuadranceSpread.PairDomain compact x p) :
    packetState (member_at h n) = (executionDatum compact).orbit n (packetState h) ∧
      CarriedInterpretation.add (packetState (member_at h n)) (packet_admitted (member_at h n))
        (GeometricNormalization.quadrance (packetState (member_at h n))
          (packet_admitted (member_at h n)) x p hd)
        (GeometricNormalization.pointLineSpread (packetState (member_at h n))
          (packet_admitted (member_at h n)) x p hd) =
          CarriedInterpretation.one (packetState (member_at h n)) (packet_admitted (member_at h n)) :=
  ⟨packet_at_eq_orbit h n, quadrance_spread_of_member (member_at h n) x p hd⟩

end Concise.NativeGeometryCarried
