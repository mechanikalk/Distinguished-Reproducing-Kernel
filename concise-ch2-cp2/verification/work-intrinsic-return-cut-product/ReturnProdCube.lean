import ReturnProdAssoc
import ReturnProdBasic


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
variable {E F O I J : Y} {U : X → Prop} {V W : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}



/-- Multiplying upper bounds bounds the closed product as well as
    the original products of members. -/
theorem pm_cube_bound (s : Start Q e f o) (ua : lub_upper Q e f U a)
    (vb : lub_upper Q e f V b) (ab : Times Q e f a b c) :
    lub_upper Q e f (pm_mul Q e f o U V) c :=
  (mc_upper (pm_fixed s)).mpr (pm_bound s ua vb ab)

/-- The product of a nonnegative cut with itself tests membership
    at every nonnegative scalar by testing its square. -/
theorem pm_square_test (s : Start Q e f o) (u : mc_pos Q e f o U)
    (ox : NormBelow Q e f o x) (xx : Times Q e f x x a) :
    U x ↔ pm_mul Q e f o U U a := by
  have p := s.1.spine
  have fx := mc_right s (adjoint_zero p) ox
  refine ⟨fun ux => pm_intro s ux ox ux ox xx,?_⟩
  intro ua
  apply (u.1.2.2 x).mpr
  refine ⟨fx,?_⟩
  intro y top
  obtain ⟨v,yy⟩ := p.product top.1.1 top.1.1
  exact (Range.sq_order p s.from_contact (cx_ab s) (lub_cone s ox)
    (lub_cone s (top.2 o u.2)) xx yy).mp (ua.2 v (pm_bound s top top yy))

/-- Every upper bound of U yields a cubed upper bound of its triple
    product. Reflection of the scalar order then recovers U exactly. -/
theorem pm_cube (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U) :
    mc_cubes Q e f o U (pm_mul Q e f o (pm_mul Q e f o U U) U) := by
  intro x a b ox xx ax
  refine ⟨fun ux => pm_intro s ((pm_square_test s u ox xx).mp ux)
    (pm_nonneg s ox ox xx) ux ox ax,?_⟩
  intro ub
  apply (u.1.2.2 x).mpr
  refine ⟨mc_right s (adjoint_zero s.1.spine) ox,?_⟩
  intro y top
  have oy := top.2 o u.2
  obtain ⟨v,z,yy,vy⟩ := mc_root_data s oy
  exact (mc_root_order h s ox oy xx ax yy vy).mp
    (ub.2 z (pm_bound s (pm_cube_bound s top top yy) top vy))

/-- Under natural bounds the old cubic membership test determines
    the actual triple product on the whole line. -/
theorem pm_cube_iff (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) :
    mc_cubes Q e f o U V ↔ ∀ x, pm_mul Q e f o (pm_mul Q e f o U U) U x ↔ V x := by
  have eval := pm_cube h s u
  constructor
  · intro uv x
    obtain ⟨_,_,_,unique⟩ := mc_root_forward h s bd u
    exact (unique _ (pm_pos s (pm_pos s u u) u) eval x).trans (unique V v uv x).symm
  intro eq x a b ox xx ax
  exact (eval x a b ox xx ax).trans (eq b)

#print axioms pm_cube_bound
#print axioms pm_square_test
#print axioms pm_cube
#print axioms pm_cube_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
