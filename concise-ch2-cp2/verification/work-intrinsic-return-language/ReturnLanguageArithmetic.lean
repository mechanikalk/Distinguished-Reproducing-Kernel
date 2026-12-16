import ReturnLanguageSum
import ReturnLanguageScale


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

def ptl_plus (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧ ptl_sum Q e x y z

def ptl_times (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e y ∧ Radial Q e z ∧ ptl_scale Q e x y z

def ptl_pair (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e z ∧ ∀ s v, ptl_scale Q e s y v → (Q z s ↔ Q x v)

theorem ptl_add (h : fc_basis Q e o) (x y z : X) :
    ptl_plus Q e x y z ↔ Projective.plus Q e x y z :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ptl_sum_iff h x y z)))

theorem ptl_mul (h : fc_basis Q e o) (x y z : X) :
    ptl_times Q e x y z ↔ Projective.times Q e x y z := by
  obtain ⟨g,c⟩ := fc_iff.mp h
  have pin : DistinctAxis Q e := ir_distinct g (ir_shorten g c).2
  constructor
  · rintro ⟨ry,rz,sc⟩
    obtain ⟨rx,T,w,d,tx,tw,row⟩ := (ptl_scale_iff h x y z).mp sc
    exact ⟨rx,ry,rz,T,d,tx,pin rz row ▸ tw⟩
  rintro ⟨rx,ry,rz,T,d,tx,tz⟩
  exact ⟨ry,rz,(ptl_scale_iff h x y z).mpr ⟨rx,T,z,d,tx,tz,fun _ => Iff.rfl⟩⟩

theorem ptl_pairing (h : fc_basis Q e o) (x y z : X) :
    ptl_pair Q e x y z ↔ Projective.pairing Q e x y z :=
  and_congr Iff.rfl ⟨fun l s v a => l s v ((ptl_scale_iff h s y v).mpr a),
    fun l s v a => l s v ((ptl_scale_iff h s y v).mp a)⟩

#print axioms ptl_plus
#print axioms ptl_times
#print axioms ptl_pair
#print axioms ptl_add
#print axioms ptl_mul
#print axioms ptl_pairing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
