import ReturnExtDivide
import ReturnExtRadius
import ReturnExtSpread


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

variable {R S T U V : X → X → Prop}
variable {H : (X → X → Prop) → Prop}

/-- Construct both paths from the response, beginning from the
    marked unit and the image of that unit. -/
theorem ex_make (r : ReturnsAt K e f o)
    (heat : ∀ x, ∃ w, Temperature.Response K e f x 3 2 w)
    (m : sc_pair (Links K) M N) (ea : M e a) :
    ∃ U V D z b, sc_pair (Links K) U V ∧ sc_pair (Links K) D D ∧
      U e z ∧ V b z ∧ D b a := by
  obtain ⟨ra,na,_⟩ := script_sign_linked_read r (mi_lift r m) ea
  obtain ⟨b,d,sb,nb,ud,db⟩ := ex_polar r ra na heat
  obtain ⟨U,V,z,g,ez,bz⟩ := ex_draw r sb nb
  have s := (mi_central r).mpr (ordered_central_scale r ud)
  obtain ⟨w,bw⟩ := s.1.1 b
  have eq := r.spine.incidence.rays.single
    (scaled_value r.spine (product_axes db).2 bw) db
  exact ⟨U,V,_,z,b,g,s,ez,bz,eq ▸ bw⟩

theorem ex_from_heat (r : ReturnsAt K e f o)
    (heat : ∀ x, ∃ w, Temperature.Response K e f x 3 2 w) :
    ex_whole (Links K) (fun D => sc_pair (Links K) D D) := by
  apply (ex_global_one r).mp
  intro M N m
  obtain ⟨a,ea⟩ := m.1.1 e
  obtain ⟨U,V,D,z,b,t⟩ := ex_make r heat m ea
  exact ⟨e,a,U,V,D,z,b,r.spine.unit,ea,t⟩

#print axioms ex_make
#print axioms ex_from_heat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
