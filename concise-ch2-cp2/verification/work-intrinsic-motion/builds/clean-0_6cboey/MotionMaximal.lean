import MotionRead
import MotionRange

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


/- The surviving pair in a regular chart contains every paired
   symmetry having its unit image. In particular it admits no strict
   enlargement preserving the entire comparison. -/
theorem return_contains (r : ReturnsAt K e f o)
    (g : LinkedPair K M N) (me : M e a) :
    Included K e c U M N ↔ Left K e U c e a := by
  constructor
  · exact fun h => h.1 _ _ me
  intro l
  obtain ⟨z,sh,hit⟩ := (survives_unit r l).2
  exact keep_pair g me sh hit

theorem maximal (r : ReturnsAt K e f o) (ret : Returns K e U c)
    (g : LinkedPair K M N)
    (l : ∀ x y, Left K e U c x y → M x y) :
    Included K e c U M N := by
  obtain ⟨a,h⟩ := ret.1.1 e
  exact (return_contains r g (l _ _ h)).mpr h

theorem same_motion (r : ReturnsAt K e f o)
    (g : Returns K e U c) (h : Returns K e V b)
    (nz : ¬ Origin (Links K) x) (l : Left K e U c x y) (m : Left K e V b x y) :
    Equivalent (Left K e U c) (Left K e V b) ∧
    Equivalent (Right K e U c) (Right K e V b) := by
  obtain ⟨a,ga⟩ := g.1.1 e
  obtain ⟨w,hw⟩ := h.1.1 e
  obtain rfl := pin_left r.spine g h nz l m ga hw
  obtain ⟨l₁,r₁⟩ := (return_contains r g ga).mpr hw
  obtain ⟨l₂,r₂⟩ := (return_contains r h hw).mpr ga
  exact ⟨fun u v => ⟨l₁ u v,l₂ u v⟩,fun u v => ⟨r₁ u v,r₂ u v⟩⟩

/- Just one regular trace, with its offset allowed to vary, contains
   every original linked pair. -/
theorem atlas (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U) (reg : Regular K e U)
    (g : LinkedPair K M N) :
    ∃ c, Radial (Links K) e c ∧ Returns K e U c ∧ Included K e c U M N ∧
      ∀ b, Included K e b U M N → b=c := by
  have p := r.spine
  have d := r.source.diagonal.tests
  have ops := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  obtain ⟨z,hit,only⟩ := (regular_iff r run).mp reg
  obtain ⟨a,me⟩ := g.1.1 e
  have rz := Escape.run_radial d ((axis_run d).mp run) hit
  obtain ⟨c,s⟩ := ops.solve p.origin rz (pin_image p g me me).1
  have sh := (plus _ _ _).mpr (ops.commute p.origin s)
  refine ⟨c,sh.1,recombine r g me sh hit only,keep_pair g me sh hit,?_⟩
  intro b inc
  obtain ⟨y,add,hy⟩ := (survives_unit r (inc.1 _ _ me)).2
  obtain rfl := only y hy
  exact ops.cancel p.origin (ops.commute p.origin ((plus _ _ _).mp add)) s

#print axioms return_contains
#print axioms maximal
#print axioms same_motion
#print axioms atlas
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
