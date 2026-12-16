import ReturnSelection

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

namespace ActionFrame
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

open SymReturn

variable {B' : X → Prop}

theorem partner_row (g : PathEquation K e f o B') (h : Partner K e a)
    (s : SameRow (Links K) a b) : Partner K e b :=
  pair_then h (g.row_pair s)

/- Postcomposition with the relation of identical rows preserves
   the calibrated image at each mark, while permitting the other
   image to be replaced by any representative of its row. -/
theorem left_row (g : PathEquation K e f o B') (l : Left K e U o e a)
    (s : SameRow (Links K) a b) : Left K e U o e b := by
  have line : LineMotion (Links K) (SameRow (Links K)) := by
    refine ⟨fun x => ⟨x,fun _ => Iff.rfl⟩,fun x => ⟨x,fun _ => Iff.rfl⟩,?_⟩
    intro x y h k
    exact ⟨fun ⟨z,r,p⟩ => ⟨z,r,fun t => (p t).trans (h t)⟩,
      fun ⟨z,r,p⟩ => ⟨z,r,fun t => (p t).trans (h t).symm⟩⟩
  have pair : LinkedPair K (SameRow (Links K)) (SameRow (Links K)) :=
    ⟨line,line,fun h p z => ⟨g.rows.2.2 h p z,g.rows.2.2 p h z⟩⟩
  intro k mk
  obtain ⟨M,N,⟨p,z,u,me,plus,fits⟩,ma⟩ := l k mk
  exact ⟨_,_,⟨linked_join p pair,z,u,⟨u,me,fun _ => Iff.rfl⟩,plus,fits⟩,a,ma,s⟩

#print axioms partner_row
#print axioms left_row
end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
