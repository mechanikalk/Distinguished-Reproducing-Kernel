import ReturnForcedFiniteKeep
import ReturnForcedFiniteExpansion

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

variable {L : X → X → X → Prop} {B : X → Prop} {S : X → Prop}
open NativeIncidencePlane (Numeral)

/-- Two-point growth forces the full retention test and its unit.
    It suffices to extend pairs sharing the mark. -/
theorem fj_criterion : po_keep Q e o L ↔ FullReply (kp_seed Q e o) L ∧
    Equivalent Q (Links L) ∧ ∀ x, ∃ T, cl_larger L (fun z => z=e ∨ z=x) T := by
  constructor
  · rintro ⟨h,_,grow⟩
    exact ⟨h.1,kp_seen h,fun x => grow _ (Release.insert x (Release.single e)) ⟨e,.inl rfl⟩⟩
  rintro ⟨r,eq,grow⟩
  exact fj_two (fj_grown r eq grow) grow

/-- A nonempty input with an extension already witnesses productivity
    of the underlying unsaturated comparison procedure. -/
theorem fj_stage_productive (w : Trial K e f o)
    (eq : L = SaturatedRead K e f (JointRead K e f o))
    (live : ∃ x, S x) {T : X → Prop} (ext : cl_larger L S T) : FullReply K L := by
  obtain ⟨x,sx⟩ := live
  obtain ⟨_,_,_,⟨_,top⟩,_⟩ := ext
  obtain ⟨z,_,_,_,xx,_⟩ := top x (.inl sx)
  obtain ⟨u,v,_,_,read⟩ := (show SaturatedRead K e f (JointRead K e f o) x x z from eq ▸ xx)
  exact ⟨e,f,o,w,⟨u,v,z,read⟩,eq⟩

/-- Evaluate at the seed's own marks. Reproduction of the input
    incidence and two-point growth suffice. Productivity, retention,
    a common contact and the larger finite stages are consequences. -/
theorem fj_raw_criterion : po_keep Q e o L ↔
    (∃ f, Trial (kp_seed Q e o) e f o ∧
      L = SaturatedRead (kp_seed Q e o) e f (JointRead (kp_seed Q e o) e f o)) ∧
    Equivalent Q (Links L) ∧ ∀ x, ∃ T, cl_larger L (fun z => z=e ∨ z=x) T := by
  apply fj_criterion.trans
  constructor
  · rintro ⟨⟨a,f,c,w,_,eq⟩,rest⟩
    obtain ⟨rfl,rfl⟩ := kp_mark w
    exact ⟨⟨f,w,eq⟩,rest⟩
  rintro ⟨⟨f,w,eq⟩,same,grow⟩
  obtain ⟨T,ext⟩ := grow e
  exact ⟨fj_stage_productive w eq ⟨e,.inl rfl⟩ ext,same,grow⟩

#print axioms fj_criterion
#print axioms fj_stage_productive
#print axioms fj_raw_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

