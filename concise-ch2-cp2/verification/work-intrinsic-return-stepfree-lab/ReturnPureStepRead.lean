import ReturnCorDatum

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

/-- A nonzero pairing supplies an incident label on the radial pencil.
    Use the captured opposite of the unit as the common contact level. -/
theorem pure_step_hit (s : Start Q e f o)
    (h : Projective.pairing Q e x k a) (na : ¬ Origin Q a) :
    ∃ t, Radial Q k t ∧ Q x t := by
  have p := s.1.spine
  obtain ⟨_,c,_,rc,_,ce⟩ := s.from_contact
  obtain ⟨i,ri,m,_⟩ := p.divide_right h.1 na rc
  obtain ⟨j,ij⟩ := adjoint_exists p ri
  have aj := (pair_hit p (line_pair p h.1 (ij.reverse p) (cx_ab s m))).mpr (p.symmetric ce)
  obtain ⟨_,_,_,w,d,ej,kw,_⟩ := scale_full p ij.1 k
  exact ⟨w,d.ray kw,(h.2 j w ⟨ij.1,_,w,d,ej,kw,fun _ => Iff.rfl⟩).mp aj⟩

theorem pure_test (s : Start Q e f o) (x : X) :
    (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x := by
  have p := s.1.spine
  obtain ⟨_,_,j,_⟩ := pair_value p x e
  rcases p.split j.1 with z|n
  · exact .inr ((Reproduction.silent_iff p p.unit).mpr (p.pin z ▸ j))
  exact .inl (pure_step_hit s j n)

#print axioms pure_step_hit
#print axioms pure_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
