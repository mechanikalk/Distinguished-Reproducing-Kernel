import ContactEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- A negative rational probe is fixed by conjugation. On the marked
   ray this operation is given by interchanging the two flag entries. -/
theorem probe_partner (d : DualTests Q e f o) {j y : Flag Q e f} {c : Probes.Fr}
    (h : Three (FlagPlane Q e f) (east d.1.geometry.spine) (north d.1.geometry.spine) j)
    (probe : NegativeProbe (FlagPlane Q e f) (east d.1.geometry.spine)
      (north d.1.geometry.spine) j c y) : y.partner = y.point := by
  have p := d.1.geometry.spine
  have hf := (flag_tests d).1.geometry
  obtain ⟨_,enc,neg⟩ := probe
  have real := h.real_neg (fr_real h (c:=c) enc) neg
  have fixed := (conjugate_iff hf.spine hf.anchor).mp (h.real_conj real)
  exact congrArg Flag.point (adjoint_unique hf.spine (flag_adjoint p y (h.real_axis real)) fixed)

#print axioms probe_partner
end Fibres
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
