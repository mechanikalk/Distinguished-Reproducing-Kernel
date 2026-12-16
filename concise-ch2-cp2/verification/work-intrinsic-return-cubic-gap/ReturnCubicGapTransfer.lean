import ReturnCubicGapImage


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

variable {C D' : Y → Y → Y → Prop}
variable {Z : Type} {P : Z → Z → Prop} {a₁ b₁ c₁ : Z}

/-- The reading at two is intrinsic under all admitted changes of
    presentation. A bridge need not initially take the units to each other. -/
theorem cb_target_iff (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (bridge : ∃ T, Bridge (Links K) (Links C) T) :
    cb_target K e ↔ cb_target C E := by
  obtain ⟨G,b,ea,ops,k,_⟩ := (tn_classification h j).1.mp bridge
  constructor
  · rintro ⟨x,y,d,add,obs⟩
    obtain ⟨i,xi⟩ := b.left x
    obtain ⟨j,yj⟩ := b.left y
    obtain ⟨z,dz⟩ := b.left d
    exact ⟨i,j,z,(ops.1 ea ea dz).mp add,(k xi yj dz).mp obs⟩
  rintro ⟨i,j,z,add,obs⟩
  obtain ⟨x,xi⟩ := b.right i
  obtain ⟨y,yj⟩ := b.right j
  obtain ⟨d,dz⟩ := b.right z
  exact ⟨x,y,d,(ops.1 ea ea dz).mpr add,(k xi yj dz).mpr obs⟩

/-- The equation can be read on any frame arising from the same solution. -/
theorem cb_frame (h : rf_solution Q e K L) (u : cx_frame K e P a₁ b₁ c₁) :
    cb_target K e ↔ cb_cube P a₁ b₁ := by
  have v := cx_direct u.1 u.2.1
  have m := (cx_scalar_iff u.2.1 u.2.1 u.1 u.1).mp ⟨Eq,bridge_identity P⟩
  exact (cb_target_iff h (tn_direct u.1) ((cx_frames u v).mpr m)).trans
    (cb_image_start u.2.1)

/-- A mismatch separates each of the two kernels individually. -/
theorem cb_separate (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (miss : ¬ cb_target K e) (hit : cb_target C E)
    (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y) :
    (¬ ir_carry T K C) ∧ (¬ ir_carry T L D') := by
  have gap : ¬ ir_carry T K C :=
    fun k => miss ((cb_target_iff h j ⟨T,tn_links left right k⟩).mpr hit)
  exact ⟨gap,fun l => gap ((tn_one h j left right).1.mpr l)⟩

/-- Equivalence on the two self-adjoint lines already tests this
    equation on the full scalar axes, even for a nonreal candidate root. -/
theorem cb_lines (h : rf_law Q e o) (s : Start Q e f o)
    (j : rf_law R E O) (t : Start R E F O) (m : cx_line Q e f R E F T) :
    cb_cube Q e f ↔ cb_cube R E F := by
  have d := (cx_frames (cx_direct h s) (cx_direct j t)).mpr
    ((cx_line_iff s t).mpr ⟨_,m⟩)
  exact (cb_image_start s).symm.trans ((cb_target_iff (tn_direct h) (tn_direct j) d).trans
    (cb_image_start t))

#print axioms cb_target_iff
#print axioms cb_frame
#print axioms cb_separate
#print axioms cb_lines
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
