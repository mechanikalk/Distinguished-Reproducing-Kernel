import ReturnExposureUnit
import ReturnExposureAdjoint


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

/-- Two changes reproduce exactly the same observations on all ordered
    pairs. M acts simultaneously, D and T in their respective slots. -/
def ev_effect (Q M D T : X → X → Prop) :=
  ∀ {x y u v r s}, M x u → M y v → D x r → T y s → ev_link Q u v r s

/-- Measure a change by its effect on the first input with the second
    input held fixed. The reference only names the resulting scale. -/
def ev_measure (Q M : X → X → Prop) (e z : X) :=
  ∃ D, Dilation Q D ∧ D e z ∧ ev_effect Q M D Eq

def ev_kernel (Q : X → X → Prop) (e x y z : X) :=
  ev_measure Q (ev_relay Q x y) e z

theorem ev_area (p : Spine Q e f o) (ab : Abelian Q e f)
    (a : Area Q e f x y z) (b : Area Q e f u v t) :
    ev_link Q x y u v ↔ z=t :=
  (ev_path p).trans (shear_class p ab ((strip_iff p ab _ _ _).mpr a)
    ((strip_iff p ab _ _ _).mpr b))

theorem ev_factor (p : Spine Q e f o) (a : Area Q e f x y z) :
    Radial Q e z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,s⟩ := a
  exact ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1

/-- A substitution with the given images of the two axes acts by one
    multiplier on every pair. The zero and dependent cases are included. -/
theorem ev_area_map (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (mi : M e i) (mj : M f j) (ar : Area Q e f i j z)
    (mx : M x u) (my : M y v) (a : Area Q e f x y b) (prod : Times Q e f b z c) :
    Area Q e f u v c := by
  obtain ⟨l,ml⟩ := m.1 b
  have r := ((strip_iff p ab _ _ _).mpr a).2
  have act := ev_natural p m ((ev_path p).mpr r) mx my ml mj
  have bl := ev_pull_scale p m mi ml (ev_radial p (ev_factor p a))
  have bc := (p.incidence.projective_scale p.moves b z c).mpr
    ⟨(product_axes prod).1,_,_,_,_,p.row_zero (product_axes prod).2,prod,
      p.times_zero_right (product_axes prod).1,p.row_zero (product_axis prod)⟩
  exact ((ev_path p).mp (ev_reverse act)).area p ab (area_scale_first p ar bl bc)

theorem ev_total_area (p : Spine Q e f o) (ab : Abelian Q e f) (x y : X) :
    ∃ z, Area Q e f x y z := by
  obtain ⟨z,t⟩ := strip_total p x y
  exact ⟨z,(strip_iff p ab _ _ _).mp t⟩

theorem ev_scaled_axis (p : Spine Q e f o) (prod : Times Q e f a b c) :
    ProjectiveScale Q e a b c :=
  (p.incidence.projective_scale p.moves a b c).mpr
    ⟨(product_axes prod).1,_,_,_,_,p.row_zero (product_axes prod).2,prod,
      p.times_zero_right (product_axes prod).1,p.row_zero (product_axis prod)⟩

#print axioms ev_effect
#print axioms ev_measure
#print axioms ev_kernel
#print axioms ev_area
#print axioms ev_factor
#print axioms ev_area_map
#print axioms ev_total_area
#print axioms ev_scaled_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
