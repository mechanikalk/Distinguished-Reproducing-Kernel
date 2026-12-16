import EdgePatches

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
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

variable {F : X → X → X}

theorem exchange_bridge (h : Reports K e o) (g : OrbitEquation K e f o)
    (t : LocalEdges K e f) : Bridge (Links K) (Links K) (ReflectsAt K e f) := by
  have forward {x y z w : X} (a : ReflectsAt K e f x y) (b : ReflectsAt K e f z w)
      (xz : Links K x z) : Links K y w := by
    obtain ⟨u,v,p,q,k⟩ := t x z xz
    exact links_swap ((patch_row h g t q b y).mp (links_swap ((patch_row h g t p a v).mp k)))
  refine ⟨everywhere h t,?_,fun a b => ⟨forward a b,forward (reflect_symm a) (reflect_symm b)⟩⟩
  intro y
  obtain ⟨_,z⟩ := everywhere h t y
  exact ⟨_,reflect_symm z⟩

/- Test the image of the first mark against every row. -/
theorem mark_exchange (B : Bridge (Links K) (Links K) (ReflectsAt K e f)) :
    ReflectsAt K e f e f := by
  obtain ⟨b,eb⟩ := B.left e
  have row : SameRow (Links K) b f := by
    intro y
    obtain ⟨x,xy⟩ := B.right y
    have q : Links K y b ↔ Links K y f := (B.edge xy eb).symm.trans (mark_test xy).1
    exact ⟨fun a => links_swap (q.mp (links_swap a)),fun a => links_swap (q.mpr (links_swap a))⟩
  intro M N u v m eu fv
  exact ⟨(eb _ _ _ _ m eu fv).1.trans (row v), (row u).symm.trans (eb _ _ _ _ m eu fv).2⟩

theorem local_iff (h : Reports K e o) (g : OrbitEquation K e f o) :
    LocalEdges K e f ↔ RawSwap K e f := by
  refine ⟨fun t => ?_,fun s => (local_of_swap s).2⟩
  have b := exchange_bridge h g t
  have ef := mark_exchange b
  exact ⟨_,coupled_reflection b,ef,reflect_symm ef⟩

#print axioms exchange_bridge
#print axioms mark_exchange
#print axioms local_iff

end EdgeTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
