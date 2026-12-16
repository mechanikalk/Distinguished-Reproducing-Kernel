import ReturnCompareBridge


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



/-- Output uniqueness follows from the solution itself. In a compact
    frame the two outputs coincide, and a radial name cannot be aliased
    even before passing to the frame. -/
theorem rv_bridge_functional (h : rf_solution Q e K L) :
    ∀ x y a b, K x y a → K x y b → a=b := by
  obtain ⟨_,_,_,_,_,u⟩ := cx_source h
  obtain ⟨_,d,_,m,_⟩ := gp_frame h u
  have q := (rf_again h).1
  have eq := ((rf_selection (rf_exist.mpr ⟨_,_,_,q⟩)).mp q).2.2.1
  intro x y a b ka kb
  obtain ⟨_,i⟩ := d.left x
  obtain ⟨_,j⟩ := d.left y
  obtain ⟨_,k⟩ := d.left a
  obtain ⟨_,l⟩ := d.left b
  have same := datum_functional (sx_dual u.2.1).1.datum _ _ _ _
    ((m i j k).mp ka) ((m i j l).mp kb)
  obtain rfl := same
  obtain ⟨_,_,_,_,mul⟩ := (eq x y b).mp kb
  exact q.1 mul.2.2.1 (d.flip.same_row k l)

theorem rv_bridge_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    rv_return K ↔ rv_return (Dual R E true) := by
  obtain ⟨_,d,_,m,_⟩ := gp_frame h u
  exact rv_transport d.left d.right m (rv_bridge_functional h)
    (datum_functional (sx_dual u.2.1).1.datum)

theorem rv_bridge_closed_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    rv_closed K ↔ rv_closed (Dual R E true) := by
  obtain ⟨_,d,_,m,_⟩ := gp_frame h u
  exact rv_closed_transport d.left d.right m

#print axioms rv_bridge_functional
#print axioms rv_bridge_frame
#print axioms rv_bridge_closed_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
