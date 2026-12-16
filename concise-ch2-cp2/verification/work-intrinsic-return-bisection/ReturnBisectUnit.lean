import ReturnBisectChain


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

variable {W : Nat → X → X → Prop} {i₀ j₀ : Nat}

/-- At a silent row, the compact table gives the unit in every
    column. Even when other rows have aliases, this value has none. -/
theorem dy_unit_row (h : rf_solution Q e K L) (ho : Origin (Links K) o) (x z : X) :
    K o x z ↔ z=e := by
  obtain ⟨Y,R,E,F,O,u⟩ := cx_source h
  obtain ⟨G,d,ee,k,_⟩ := gp_frame h u
  obtain ⟨_,go⟩ := d.left o
  have oo : G o O := u.2.1.1.spine.pin ((d.origin go).mp ho) ▸ go
  obtain ⟨y,xy⟩ := d.left x
  have ret := (sx_dual u.2.1).1
  have one : Dual R E true O y E := ret.1.1 y
  constructor
  · intro cell
    obtain ⟨w,zw⟩ := d.left z
    have eq := datum_functional ret.datum _ _ _ _ ((k oo xy zw).mp cell) one
    exact (rf_again h).1.1 (.inl rfl)
      (d.flip.same_row (eq ▸ zw : G z E) ee)
  rintro rfl
  exact (k oo xy ee).mpr one

/-- The table supplies both the silent row and the unit input
    to the interval law. -/
def dy_intrinsic (K : X → X → X → Prop) : Prop :=
  ∃ o e, Origin (Links K) o ∧ K o o e ∧ dy_law (Links K) e o

theorem dy_unmark (h : rf_solution Q e K L) : dy_intrinsic K ↔ dy_table K e := by
  constructor
  · rintro ⟨o,a,ho,cell,law⟩
    obtain rfl := (dy_unit_row h ho o a).mp cell
    exact ⟨o,ho,law⟩
  rintro ⟨o,ho,law⟩
  exact ⟨o,e,ho,(dy_unit_row h ho o e).mpr rfl,law⟩

#print axioms dy_unit_row
#print axioms dy_intrinsic
#print axioms dy_unmark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
