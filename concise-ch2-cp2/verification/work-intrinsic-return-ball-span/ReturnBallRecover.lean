import ReturnBallBase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- When x³ = 2, the shifted cube v = (x+1)³ satisfies vx = v+3.
    With r = x(x+1), this follows from v = 3(1+r) and (1+r)x = 2+r. -/
theorem bs_recover (s : Start Q e f o) (two : Plus Q e f e e d) (three : Plus Q e f d e n)
    (xx : Times Q e f x x a) (ax : Times Q e f a x d) (xe : Plus Q e f x e u)
    (uv : Cube Q e u v) (vx : Times Q e f v x b) : Plus Q e f v n b := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  have rx := (product_axes xx).1
  have cx : Cube Q e x d := ⟨a,(mul _ _ _).mpr xx,(mul _ _ _).mpr ax⟩
  obtain ⟨r,xu⟩ := p.product rx xe.1
  obtain ⟨_,nr⟩ := p.product three.1 (product_axis xu)
  have expand := cube_plus_unit p two three xe xu cx uv three nr
  obtain ⟨q,er⟩ := g.sum_exists p.origin (adjoint_unit p).1 (product_axis xu)
  obtain ⟨_,nq'⟩ := p.product three.1 er.1
  have ne := p.unit_right three.1
  have nq : Times Q e f n q v := g.single p.origin (p.left_dist er ne nr nq') expand ▸ nq'
  have sum := p.left_dist xe xx (p.unit_right rx) xu
  obtain ⟨_,prod⟩ := p.product (product_axis xu) rx
  have da := p.right_dist sum ax xx prod
  obtain ⟨w,qx⟩ := p.product er.1 rx
  have step := p.right_dist (g.commute p.origin er) prod (p.unit_left rx) qx
  have dr := add_chain p da sum step
  have eq := add_chain p two er dr
  exact p.left_dist (g.commute p.origin eq) nq ne (mul_chain p nq qx vx)

#print axioms bs_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
