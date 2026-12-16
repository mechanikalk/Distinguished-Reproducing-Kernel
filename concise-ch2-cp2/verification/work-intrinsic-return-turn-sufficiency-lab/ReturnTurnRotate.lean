import ReturnTurnColumns

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1400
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

variable {A B C G H J P T U V : X → X → Prop} {r q : X}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Change to a pair of axes without changing a pairing value. -/
theorem ts_rotate (p : Spine Q e f o) (anc : Anchor Q e) (x : X) :
    ∃ D y, Transport (Projective.pairing Q e) D ∧ D x y ∧ Radial Q e y := by
  obtain ⟨_,t,d,xt,rt⟩ := p.orbits.transitive x
  obtain ⟨u,eu⟩ := d.right e
  obtain ⟨v,fv⟩ := d.right f
  obtain ⟨a,ra,xu,_⟩ := pair_value p x u
  have xv := silent_pair p (silent_bridge d.flip xt fv
    (fun k r hit => p.origin _ (((p.low t).mp rt k r).mpr hit)))
  refine ⟨ReadAxes Q e f u v,a,⟨axes_total p u v,axes_onto p d.flip eu fv anc,?_⟩,
    ⟨a,o,xu,xv,p.row_zero ra⟩,ra⟩
  intro _ _ _ _ l r
  exact axes_pair p anc d.flip eu fv l r

#print axioms ts_rotate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
