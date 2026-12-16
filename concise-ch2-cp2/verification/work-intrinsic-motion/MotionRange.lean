import MotionTrace
import MotionPersist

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

namespace MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- Containment concerns every pair in each of the two relations,
   including inputs off the axis. -/
def Included (K : X → X → X → Prop) (e o : X) (U M N : X → X → Prop) :=
  (∀ x u, M x u → Left K e U o x u) ∧ (∀ y v, N y v → Right K e U o y v)

def RangeLaw (K : X → X → X → Prop) (e o : X) :=
  ∀ M N, LinkedPair K M N → ∀ H J v, LinkedPair K H J → H e v → Links K e v →
    ∃ U, Trace (Links K) e U ∧
      (Included K e o U M N ∨ Included K e o U (Chain H N) (Chain J M))

theorem included_iff (r : ReturnsAt K e f o) (g : LinkedPair K M N) (me : M e x) :
    Included K e o U M N ↔ Intersects (Links K) e U x := by
  have p := r.spine
  have rx := (pin_image p g me me).1
  have ops := Seed.moves p.incidence p.moves
  have sh := ops.commute p.origin (ops.plus_zero rx p.origin)
  have plus := p.incidence.projective_plus p.moves
  constructor
  · intro h
    obtain ⟨z,add,hit⟩ := (survives_unit r (h.1 _ _ me)).2
    exact (ops.cancel p.origin ((plus _ _ _).mp add) sh) ▸ hit
  exact keep_pair g me ((plus _ _ _).mpr sh)

theorem range_at (r : ReturnsAt K e f o) (g : LinkedPair K M N)
    (h : LinkedPair K D T) (hv : D e v) (ev : Links K e v) (mx : M e x) :
    Seen (Links K) e x ↔
    ∃ U, Trace (Links K) e U ∧
      (Included K e o U M N ∨ Included K e o U (Chain D N) (Chain T M)) := by
  obtain ⟨y,ny⟩ := g.2.1.1 v
  have other := linked_join h g.swap
  have bv : Chain D N e y := ⟨v,hv,ny⟩
  have rx := (pin_image r.spine g mx mx).1
  have ry := (pin_image r.spine other bv bv).1
  apply (seen_zero_shift r.source.diagonal.tests rx ry ((g.link mx ny).mp ev)).trans
  exact exists_congr fun _ => and_congr Iff.rfl
    (or_congr (included_iff r g mx).symm (included_iff r other bv).symm)

theorem range_iff (r : ReturnsAt K e f o) :
    RangeLaw K e o ↔ Seen (Links K) e e ∧ Invariant K e := by
  have p := r.spine
  have d := r.source.diagonal.tests
  have all := (seen_iff d).trans (orbit_iff r).symm
  apply Iff.trans _ all
  constructor
  · intro law x rx nx
    obtain ⟨_,v,_,rv,_,ve⟩ := d.1.geometry.anchor
    have pick {z} (rz : Radial (Links K) e z) (nz : ¬ Origin (Links K) z) : Partner K e z :=
      ((datum_axis_orbit r.datum).1 _ ((p.aligned_axis _).mpr rz)).resolve_left
        (fun h => nz (h.symm ▸ p.origin))
    obtain ⟨M,N,g,mx⟩ := pick rx nx
    obtain ⟨H,J,h,hv⟩ := pick rv (fun z => z e ve)
    have ev := p.symmetric ve
    exact (range_at r g h hv ev mx).mpr (law M N g H J v h hv ev)
  intro allSeen M N g H J v h hv ev
  obtain ⟨x,mx⟩ := g.1.1 e
  exact (range_at r g h hv ev mx).mp
    (allSeen x (pin_image p g mx mx).1 (fun z => p.unit ((g.zero mx).mpr z)))

#print axioms Included
#print axioms RangeLaw
#print axioms included_iff
#print axioms range_at
#print axioms range_iff
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
