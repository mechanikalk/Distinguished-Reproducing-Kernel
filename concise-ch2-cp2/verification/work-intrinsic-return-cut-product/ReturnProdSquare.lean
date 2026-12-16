import ReturnProdCube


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



/-- On nonnegative cuts, inclusion of squares reflects inclusion of
    the original cuts. Only nonnegative arguments require a test. -/
theorem pm_sqrt_le (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (sub : ∀ a, pm_mul Q e f o U U a → pm_mul Q e f o V V a) :
    ∀ x, U x → V x := by
  intro x ux
  have fx := mc_fixed u.1 ux
  rcases lub_total h s fx (adjoint_zero s.1.spine) with xo|ox
  · exact mc_down s v.1 v.2 xo
  obtain ⟨a,xx⟩ := s.1.spine.product fx.1 fx.1
  exact (pm_square_test s v ox xx).mpr (sub a ((pm_square_test s u ox xx).mp ux))

/-- Take the hull of nonnegative inputs whose squares belong to U.
    Each upper bound of U has an original nonnegative square root.
    This bounds the new hull, so no natural bound is needed. -/
theorem pm_sqrt (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U) :
    ∃ W, mc_pos Q e f o W ∧ (∀ x, pm_mul Q e f o W W x ↔ U x) ∧
      ∀ V, mc_pos Q e f o V → (∀ x, pm_mul Q e f o V V x ↔ U x) → ∀ x, V x ↔ W x := by
  have p := s.1.spine
  have fo := adjoint_zero p
  let D := fun x => NormBelow Q e f o x ∧ ∃ a, Times Q e f x x a ∧ U a
  have fixed : ∀ x, D x → Adjoint Q e f x x := fun _ dx => mc_right s fo dx.1
  have pop : D o := ⟨norm_refl p fo.1,o,p.times_zero_right fo.1,u.2⟩
  have bound {b} (top : lub_upper Q e f U b) : ∃ y, lub_upper Q e f D y ∧ Times Q e f y y b := by
    obtain ⟨y,sy,yy⟩ := ge_root h s (lub_cone s (top.2 o u.2))
    refine ⟨y,⟨norm_square_fixed p sy,?_⟩,yy⟩
    rintro x ⟨ox,a,xx,ua⟩
    exact (Range.sq_order p s.from_contact (cx_ab s) (lub_cone s ox) sy xx yy).mp (top.2 a ua)
  obtain ⟨_,high⟩ := u.1.2.1
  obtain ⟨y,ty,_⟩ := bound high
  let W := mc_hull Q e f D
  have w : mc_pos Q e f o W := ⟨mc_close s fixed ⟨o,pop⟩ ⟨y,ty⟩,mc_in fo pop⟩
  have ww := pm_pos s w w
  have eq : ∀ x, pm_mul Q e f o W W x ↔ U x := by
    intro x
    constructor
    · intro q
      apply (u.1.2.2 x).mpr
      refine ⟨q.1,?_⟩
      intro b top
      obtain ⟨z,tz,zz⟩ := bound top
      have tw : lub_upper Q e f W z := (mc_upper fixed).mpr tz
      exact q.2 b (pm_bound s tw tw zz)
    intro ux
    rcases lub_total h s fo (mc_fixed u.1 ux) with ox|xo
    · obtain ⟨z,sz,zz⟩ := ge_root h s (lub_cone s ox)
      have oz := lub_nonneg s sz
      exact (pm_square_test s w oz zz).mp (mc_in (norm_square_fixed p sz) ⟨oz,x,zz,ux⟩)
    exact mc_down s ww.1 ww.2 xo
  refine ⟨W,w,eq,?_⟩
  intro V v ve x
  exact ⟨pm_sqrt_le h s v w (fun a => ((ve a).trans (eq a).symm).mp) x,
    pm_sqrt_le h s w v (fun a => ((eq a).trans (ve a).symm).mp) x⟩

#print axioms pm_sqrt_le
#print axioms pm_sqrt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
