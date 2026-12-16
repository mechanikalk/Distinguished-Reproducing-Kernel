import ReturnRigidEntry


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

theorem ge_touch (al : Aligned Q x y) (xt : Q x t) (yt : Q y t) : SameRow Q x y := by
  obtain ⟨z,rz,row⟩ := al
  obtain rfl := rz.resolve_right (fun miss => miss ⟨t,xt,(row t).mpr yt⟩)
  exact row

/-- A fixed row for one component fixes each neighboring row for
    the other component. -/
theorem ge_next (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N)
    (xu : M x u) (r : SameRow Q x u) (yv : N y v) (xy : Q x y) :
    SameRow Q y v :=
  ge_touch (m.2.1.aligned yv) (sym _ _ xy) (sym _ _ ((r v).mpr ((m.2.2 xu yv).mp xy)))

theorem ge_pass (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N)
    (xu : M x u) (r : SameRow Q x u) (yv : M y v)
    (share : ∃ t, Q x t ∧ Q y t) : SameRow Q y v := by
  obtain ⟨t,xt,yt⟩ := share
  obtain ⟨w,tw⟩ := m.2.1.1 t
  exact ge_next sym (sc_swap sym m) tw (ge_next sym m xu r tw xt) yv (sym _ _ yt)

/-- A moving point lies on the direction of every fixed row. -/
theorem ge_spread (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (yv : M y v) :
    SameRow Q y v ∨ ∀ x u, M x u → SameRow Q x u → Radial Q x y := by
  obtain ⟨a,ra,row⟩ := m.1.aligned yv
  rcases ra with eq|miss
  · subst a
    exact .inl row
  right
  intro x u xu r
  right
  intro share
  have same := ge_pass sym m xu r yv share
  obtain ⟨t,_,yt⟩ := share
  exact miss ⟨t,yt,(row t).mpr ((same t).mp yt)⟩

theorem ge_off (sym : ∀ x y, Q x y → Q y x)
    (live : ¬ Origin Q f) (quiet : sx_quiet Q e f) :
    ¬ ∀ y, Aligned Q e y := by
  intro all
  apply live
  intro y fy
  obtain ⟨a,ra,row⟩ := all y
  exact quiet a ra (sym _ _ ((row f).mpr (sym _ _ fy)))

#print axioms ge_touch
#print axioms ge_next
#print axioms ge_pass
#print axioms ge_spread
#print axioms ge_off
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
