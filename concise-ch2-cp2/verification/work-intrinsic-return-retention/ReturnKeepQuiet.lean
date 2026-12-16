import ReturnShiftSelection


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

/-- If the retained motions at one position in the label orbit fix
    every row, the same holds at every position. Conjugation uses
    the converse relation, so point representatives need not be unique. -/
theorem kp_quiet (p : Spine (Links K) e f o) (l : LabelOrbit K e x) (r : LabelOrbit K e y)
    (a : Still (Links K) (Remain (Links K) (Transport K) x)) :
    Still (Links K) (Remain (Links K) (Transport K) y) := by
  obtain ⟨M,m,ex⟩ := l
  obtain ⟨N,n,ey⟩ := r
  let C := Chain (Reverse M) N
  have tr : Transport K C := label_chain (orbit_back m) n
  have xy : C x y := ⟨e,ex,ey⟩
  have br := Transport.links tr
  rintro D ⟨d,q⟩ u v uv
  have quiet : QuietAt (Links K) x (Chain C (Chain D (Reverse C))) := by
    rintro i j ⟨s,is',t,st,jt⟩
    exact br.flip.same xy is' jt (q s t st)
  obtain ⟨i,iu⟩ := br.right u
  obtain ⟨j,jv⟩ := br.right v
  have row := a _ ⟨label_chain tr (label_chain d (orbit_back tr)),quiet⟩
    i j ⟨u,iu,v,uv,jv⟩
  have same (k : X) : Same (Links K) k u v := by
    obtain ⟨_,hk⟩ := br.right k
    exact br.same hk iu jv (fun t _ => row t)
  exact p.separate (same e) (same f)

#print axioms kp_quiet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
