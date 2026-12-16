import MotionPin
import MotionPrefix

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


/- A finite test constrains a full linked pair only through the unit
   image of its first member. The origin of the affine chart can move
   so that the zero scalar never needs to act as a bijective motion. -/
def Pass (K : X → X → X → Prop) (e : X) (U : X → X → Prop) (c k : X)
    (M N : X → X → Prop) :=
  let P := Links K
  LinkedPair K M N ∧
    ∃ z a, M e a ∧ Projective.plus P e c z a ∧
      ∀ j, Mark P e j → Flow.Later P e j k → Fits P e U z j

def Left (K : X → X → X → Prop) (e : X) (U : X → X → Prop) (c x u : X) :=
  ∀ k, Mark (Links K) e k → ∃ M N, Pass K e U c k M N ∧ M x u

def Right (K : X → X → X → Prop) (e : X) (U : X → X → Prop) (c x u : X) :=
  ∀ k, Mark (Links K) e k → ∃ M N, Pass K e U c k M N ∧ N x u

def Returns (K : X → X → X → Prop) (e : X) (U : X → X → Prop) (c : X) :=
  LinkedPair K (Left K e U c) (Right K e U c)

theorem can_shift (r : ReturnsAt K e f o) (rz : Radial (Links K) e z) :
    ∃ c a M N, (c=o ∨ c=e) ∧ LinkedPair K M N ∧ M e a ∧ Projective.plus (Links K) e c z a := by
  have p := r.spine
  have ops := Seed.moves p.incidence p.moves
  have pick (a) (ra : Radial (Links K) e a) (nz : ¬ Origin (Links K) a) : Partner K e a :=
    ((datum_axis_orbit r.datum).1 a ((p.aligned_axis a).mpr ra)).resolve_left
      (fun eq => nz (eq.symm ▸ p.origin))
  rcases p.split rz with hz|nz
  · obtain rfl := p.pin hz
    obtain ⟨M,N,g,me⟩ := pair_self K e
    exact ⟨e,e,M,N,.inr rfl,g,me,(p.incidence.projective_plus p.moves _ _ _).mpr
      (ops.plus_zero (.inl rfl) p.origin)⟩
  obtain ⟨M,N,g,me⟩ := pick z rz nz
  exact ⟨o,z,M,N,.inl rfl,g,me,(p.incidence.projective_plus p.moves _ _ _).mpr
    (ops.commute p.origin (ops.plus_zero rz p.origin))⟩

theorem prefix_pass (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U)
    (mk : Mark (Links K) e k) :
    ∃ c M N, (c=o ∨ c=e) ∧ Pass K e U c k M N := by
  obtain ⟨z,rz,_,fit⟩ := finite_fit r.source.diagonal.tests run mk
  obtain ⟨c,a,M,N,chart,pair,hit,add⟩ := can_shift r rz
  exact ⟨c,M,N,chart,pair,z,a,hit,add,fit⟩

theorem keep_pair (g : LinkedPair K M N) (me : M e a)
    (add : Projective.plus (Links K) e c z a) (hit : Intersects (Links K) e U z) :
    (∀ x y, M x y → Left K e U c x y) ∧ (∀ x y, N x y → Right K e U c x y) := by
  have pass (k) : Pass K e U c k M N := ⟨g,z,a,me,add,fun j mj _ => hit j mj⟩
  exact ⟨fun _ _ mx k _ => ⟨M,N,pass k,mx⟩,fun _ _ ny k _ => ⟨M,N,pass k,ny⟩⟩

theorem pass_self (p : Spine Q e f o) (mj : Mark Q e j) : Flow.Later Q e j j :=
  ⟨o,.zero p.origin,(p.incidence.projective_plus p.moves _ _ _).mpr
    ((Seed.moves p.incidence p.moves).plus_zero mj.radial p.origin)⟩

#print axioms Pass
#print axioms Left
#print axioms Right
#print axioms Returns
#print axioms can_shift
#print axioms prefix_pass
#print axioms keep_pair
#print axioms pass_self
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
