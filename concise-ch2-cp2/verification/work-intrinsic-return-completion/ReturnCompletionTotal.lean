import ReturnCompletionLift
import ReturnCompletionDensity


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

theorem lub_unit_positive (s : Start Q e f o) : NormLess Q e o e := by
  have a := s.1.spine
  have u : SquareValue Q e f e := ⟨e,e,adjoint_unit a,a.unit_right (.inl rfl)⟩
  exact lub_lt s (lub_nonneg s u) (fun eq => a.unit (eq ▸ a.origin))

theorem lub_nonnegative_image (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (c : lub_decided R E F O) (ax : Adjoint Q e f x x) (ox : NormBelow Q e f o x) :
    ∃ I, lub_match Q e f R E F T x I := by
  have a := s.1.spine
  rcases lub_cases h s (adjoint_unit a) ax with ex|xe
  · have oe := lub_unit_positive s
    have pos := norm_strict_left a s.from_contact oe (lub_le s ex)
    obtain ⟨y,ay,xy⟩ := cx_hua_reciprocal a ax (lub_live s pos)
    have oy := lub_pos_inv s pos xy
    have ye := (lub_inv_le s oe pos (a.unit_right (.inl rfl)) xy).mp (lub_le s ex)
    obtain ⟨J,yj⟩ := lub_bounded h s k t p m c ay (lub_le s oy) ye
    have oj := (lub_compare h s k t p q m
      (lub_generated h s k t m (ge_match_unit s t m).2) yj).mp oy
    obtain ⟨I,_,ji⟩ := cx_hua_reciprocal t.1.spine yj.2.1 (lub_live t oj)
    exact ⟨I,lub_reciprocal h s k t p q m yj oy (cx_ab s xy) ji⟩
  exact lub_bounded h s k t p m c ax ox xe

/-- The source only needs separation by generated comparisons.
    The target with suprema for decided generated sets supplies the image of every fixed scalar. -/
theorem lub_image (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (c : lub_decided R E F O) (x : X) (ax : Adjoint Q e f x x) :
    ∃ I, lub_match Q e f R E F T x I := by
  rcases cb_sign h s ax with sx|⟨y,xy,sy⟩
  · exact lub_nonnegative_image h s k t p q m c ax (lub_nonneg s sx)
  obtain ⟨J,yj⟩ := lub_nonnegative_image h s k t p q m c
    (norm_square_fixed s.1.spine sy) (lub_nonneg s sy)
  obtain ⟨I,_,ji⟩ := cx_mirror t.1.spine yj.2.1
  have yx := (Seed.moves s.1.spine.incidence s.1.spine.moves).commute s.1.spine.origin xy
  exact ⟨I,lub_negate h s k t p q m yj yx ji⟩

#print axioms lub_unit_positive
#print axioms lub_nonnegative_image
#print axioms lub_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
