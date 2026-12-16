import ReturnOrbitSignImage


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
variable {x' y' z' w' u' v' : X}

/-- A left-total correspondence. Each table may independently
    keep or interchange its two readings at each pair of points. -/
def ro_sign_motion (K L : X → X → X → Prop) (D : X → X → Prop) : Prop :=
  (∀ x, ∃ u, D x u) ∧
  ∀ {x y u v}, D x u → D y v → nx_echo K x y u v ∧ nx_echo L x y u v

theorem ro_sign_cell (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : D x u) (dy : D y v) :
    SameProbes (Links K) x y u v ∨ SameProbes (Links K) x y v u := by
  obtain ⟨pos,neg⟩ := m.2 dx dy
  exact nx_joint du pos neg

/-- Intrinsic addition follows from the two readings, even for embeddings. -/
theorem ro_sign_sum (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : D x x') (dy : D y y') (dz : D z z') (sum : IntrinsicSum (Links K) x y z) :
    IntrinsicSum (Links K) x' y' z' :=
  ro_sign_push (datum_returns_at du.1).spine (fun a b => ro_sign_cell du m a b) dx dy dz sum

theorem ro_sign_column (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : D x x') (dy : D y y') (dw : D w w') :
    (SameProbes (Links K) x w x' w' ∧ SameProbes (Links K) y w y' w') ∨
    (SameProbes (Links K) x w w' x' ∧ SameProbes (Links K) y w w' y') := by
  have p := (datum_returns_at du.1).spine
  obtain ⟨z,g⟩ := sum_full p x y
  obtain ⟨z',dz⟩ := m.1 z
  have other := ro_sign_sum du m dx dy dz g
  have t := ro_sign_add p g other (w:=w) (w':=w')
  exact ro_sign_join (ro_sign_cell du m dx dw) (ro_sign_cell du m dy dw)
    ((ro_sign_cell du m dz dw).imp t.1 t.2)

theorem ro_sign_row (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : D x x') (ds : D u u') (dt : D v v') :
    (SameProbes (Links K) x u x' u' ∧ SameProbes (Links K) x v x' v') ∨
    (SameProbes (Links K) x u u' x' ∧ SameProbes (Links K) x v v' x') := by
  have p := (datum_returns_at du.1).spine
  exact (ro_sign_column du m ds dt dx).imp
    (fun h => ⟨ro_sign_flip p h.1,ro_sign_flip p h.2⟩)
    (fun h => ⟨ro_sign_flip p h.1,ro_sign_flip p h.2⟩)

/-- Add the row indices and apply column cancellation simultaneously
    at both column indices. The two cells need share no point. -/
theorem ro_sign_rectangle (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : D x x') (dy : D y y') (ds : D u u') (dt : D v v') :
    (SameProbes (Links K) x u x' u' ∧ SameProbes (Links K) y v y' v') ∨
    (SameProbes (Links K) x u u' x' ∧ SameProbes (Links K) y v v' y') := by
  have p := (datum_returns_at du.1).spine
  obtain ⟨z,g⟩ := sum_full p x y
  obtain ⟨z',dz⟩ := m.1 z
  have other := ro_sign_sum du m dx dy dz g
  have a := ro_sign_add p g other (w:=u) (w':=u')
  have b := ro_sign_add p g other (w:=v) (w':=v')
  have t := ro_sign_join (ro_sign_row du m dx ds dt) (ro_sign_row du m dy ds dt)
    ((ro_sign_row du m dz ds dt).imp
       (fun h => and_congr (a.1 h.1) (b.1 h.2))
       (fun h => and_congr (a.2 h.1) (b.2 h.2)))
  exact t.imp (fun h => ⟨h.1.1,h.2.2⟩) (fun h => ⟨h.1.1,h.2.2⟩)

#print axioms ro_sign_motion
#print axioms ro_sign_cell
#print axioms ro_sign_sum
#print axioms ro_sign_column
#print axioms ro_sign_row
#print axioms ro_sign_rectangle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

