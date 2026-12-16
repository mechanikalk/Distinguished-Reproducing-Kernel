import ReturnHalfTests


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

/-- Decide membership of an arbitrary point in the unit interval.
    Height detects the radial axis. On that axis compare the point with
    its adjoint before testing the two inequalities on the fixed line. -/
theorem hr_decide (h : rf_law Q e o) (s : Start Q e f o) (y : X) :
    dy_in Q e o e y ∨ ¬ dy_in Q e o e y := by
  have p := s.1.spine
  have test := norm_test p s.from_contact
  have fixed (hit : dy_in Q e o e y) : Adjoint Q e f y y :=
    norm_square_fixed p (lub_cone s ((test o y).mp hit.1))
  obtain ⟨a,b,g⟩ := p.cover y
  rcases axis_split p g.2.1 (zero_axis p.origin) with bo|ne
  · have ya := p.axis g.1 (p.labels (bo ▸ g : Grid Q e f a o y) (p.row_zero g.1))
    have ry : Radial Q e y := ya.symm ▸ g.1
    obtain ⟨z,adj⟩ := adjoint_exists p ry
    rcases axis_split p adj.1 ry with zy|diff
    · have fy : Adjoint Q e f y y := zy ▸ adj
      rcases lub_decide_le h s (adjoint_zero p) fy with oy|lo
      · rcases lub_decide_le h s fy (adjoint_unit p) with ye|hi
        · exact .inl ⟨(test o y).mpr oy,(test y e).mpr ye⟩
        exact .inr (fun hit => hi ((test y e).mp hit.2))
      exact .inr (fun hit => lo ((test o y).mp hit.1))
    exact .inr (fun hit => diff (adjoint_unique p adj (fixed hit)))
  exact .inr (fun hit => ne (p.height g (p.row_zero (fixed hit).1) (fun _ => Iff.rfl)))

#print axioms hr_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
