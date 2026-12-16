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

local notation "L" => Links K

/-- A turn carries a transverse direction back to each point. -/
theorem tr_perp (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (nf : ¬ Origin L f) (ef : sx_quiet L e f) (x : X) :
    ∃ k, ¬ Origin L k ∧ sx_quiet L k x := by
  obtain ⟨a,⟨D,d,xa⟩,al⟩ := rot x
  have br := Transport.links d
  obtain ⟨k,kf⟩ := br.right f
  refine ⟨k,fun z => nf ((br.origin kf).mp z),sn_move_quiet br.flip kf xa ?_⟩
  intro t rt hit
  have na : ¬ Origin L a := fun z => z t hit
  have ae := sc_orbit ho ax rot na ne (total_aligned_flip al)
  have same : Same L e o f :=
    fun c rc => ⟨fun h => (ho c h).elim,fun h => (ef c rc h).elim⟩
  have af : sx_quiet L a f :=
    fun j rj h => ho j (((cm_partner_same ae o f).mp same j rj).mpr h)
  exact sc_reverse ho ax rot nf af t rt hit

/-- Move the first point to the origin to obtain a common line. -/
theorem tr_join_line (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (p : Generation.Parallel L M) (oe : M o e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (x y : X) :
    ∃ k, ¬ Origin L k ∧ Same L k x y := by
  obtain ⟨_,m,ox⟩ := rl_translate ho ne ax rot p oe x
  obtain ⟨z,zy⟩ := m.onto y
  obtain ⟨k,nk,kz⟩ := tr_perp ho ne ax rot nf ef z
  exact ⟨k,nk,(m.compare nk ox zy).mp
    (fun c rc => ⟨fun h => (ho c h).elim,fun h => (kz c rc h).elim⟩)⟩

#print axioms tr_perp
#print axioms tr_join_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
