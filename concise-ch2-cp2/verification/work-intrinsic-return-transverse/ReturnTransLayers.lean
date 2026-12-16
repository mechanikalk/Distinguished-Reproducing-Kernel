import ReturnKeepLoop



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


/-- The relational iteration can be transferred without asserting
    equality between functions or equality between propositions. -/
theorem tr_layers (s : Equivalent Q (Links K)) (r : sx_return Q e) :
    sx_return (Links K) e := by
  obtain ⟨S,l,se,all⟩ := r
  let P := fun U : X → Prop => ∃ V, sx_layer (Links K) e V ∧ ∀ x, U x ↔ V x
  have base : P (sx_quiet Q e) :=
    ⟨_,fun _ first _ => first,fun _ => sc_transfer s⟩
  have step : ∀ U, P U → P (sx_next Q U) := by
    rintro U ⟨V,h,b⟩
    refine ⟨sx_next (Links K) V,fun R first more => more V (h R first more),?_⟩
    intro z
    constructor
    · rintro ⟨y,n,u,q⟩
      exact ⟨y,fun a => n ((s.origin y).mpr a),(b y).mp u,(sc_transfer s).mp q⟩
    rintro ⟨y,n,u,q⟩
    exact ⟨y,fun a => n ((s.origin y).mp a),(b y).mpr u,(sc_transfer s).mpr q⟩
  obtain ⟨V,v,b⟩ := l P base step
  exact ⟨V,v,(b e).mp se,fun x h => (aligned_change s e x).mp (all x ((b x).mpr h))⟩

/-- A genuine contact at the reference gives contacts at every live
    point, without a global decidability or choice principle. -/
theorem tr_filled (ho : Origin (Links K) o) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ea : Links K e a) (nf : ¬ Origin (Links K) f) :
    ∃ u, Links K u f := by
  obtain ⟨b,⟨D,d,fb⟩,ab⟩ := rot f
  have br := Transport.links d
  obtain ⟨_,_,p,eb⟩ := sc_at ho ax (fun z => nf ((br.origin fb).mpr z)) ab
  obtain ⟨y,ay⟩ := p.2.1.1 a
  obtain ⟨x,xy⟩ := br.right y
  exact ⟨x,links_swap ((br.edge fb xy).mpr ((p.link eb ay).mp ea))⟩

#print axioms tr_layers
#print axioms tr_filled
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
