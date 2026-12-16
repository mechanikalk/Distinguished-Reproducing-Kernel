import ReturnShiftTest
import ReturnShiftFork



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


/-- Two translated contacts of a live point suffice to identify an
    already existing shifted row. -/
theorem sh_two (r : ReturnsAt K e f o)
    (g : RowChart (Links K) e f o b y x) (ne : i≠j)
    (xi : Links K x i) (xj : Links K x j)
    (iu : IntrinsicSum (Links K) y i u) (jv : IntrinsicSum (Links K) y j v)
    (au : Links K a u) (av : Links K a v) : RowChart (Links K) e f o a y x := by
  have p := r.spine
  have h := sh_shift p g
  have row := sh_pin_row r (sh_distinct p ne iu jv) au av (h _ _ xi iu) (h _ _ xj jv)
  apply (row_test p).mpr
  intro w z wz
  exact (row z).trans ((row_test p).mp g _ _ wz)

/-- The inclusion of old contacts forces equality, even when the
    available point names lack decidable equality. -/
theorem sh_force (r : ReturnsAt K e f o) (nx : x≠o) :
    sh_keep (Links K) x y a ↔ RowChart (Links K) e f o a y x := by
  refine ⟨?_,sh_shift r.spine⟩
  intro h
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨b,g⟩ := sh_exists p anc h
  obtain ⟨i,j,ne,xi,xj⟩ := sh_fork r nx
  obtain ⟨u,iu⟩ := sum_full p y i
  obtain ⟨v,jv⟩ := sum_full p y j
  exact sh_two r g ne xi xj iu jv (h _ _ xi iu) (h _ _ xj jv)

/-- For a live x, it is enough to preserve two distinct old contacts
    and to exclude the translated origin from the new row. -/
theorem sh_finite (r : ReturnsAt K e f o) (nx : x≠o) :
    sh_keep (Links K) x y a ↔ ¬ Links K a y ∧
      ∃ i j u v, i≠j ∧ Links K x i ∧ Links K x j ∧
        IntrinsicSum (Links K) y i u ∧ IntrinsicSum (Links K) y j v ∧
        Links K a u ∧ Links K a v := by
  obtain ⟨p,anc,_⟩ := geometry r
  constructor
  · intro h
    obtain ⟨i,j,ne,xi,xj⟩ := sh_fork r nx
    obtain ⟨u,iu⟩ := sum_full p y i
    obtain ⟨v,jv⟩ := sum_full p y j
    exact ⟨((sh_force r nx).mp h).away p,i,j,u,v,ne,xi,xj,iu,jv,h _ _ xi iu,h _ _ xj jv⟩
  rintro ⟨miss,i,j,u,v,ne,xi,xj,iu,jv,au,av⟩
  obtain ⟨b,g⟩ := (row_domain p anc a y).mpr miss
  have row := sh_pin_row r ne xi xj (((row_test p).mp g i u iu).mp au)
    (((row_test p).mp g j v jv).mp av)
  exact fun t z xt tz => sh_shift p g t z ((row t).mp xt) tz

#print axioms sh_two
#print axioms sh_force
#print axioms sh_finite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
