import ReturnHalfTower
import ReturnHalfField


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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

open Concise.FieldModel Concise.ClaudeModel

/-- The listed complexified plane keeps both the bounded fixed line
    and the realized compact reading associated to a cube root of two. -/
theorem hr_history_field {B : Type} [Fld B] (real : ∀ a : B, Fld.conj a = a)
    (sign : ∀ a : B, (∃ b, b*b=a) ∨ (∃ b, b*b= -a))
    (root : ∃ x : B, x*x*x = Fld.one + Fld.one)
    (l : Listing B) (bound : ∀ a : B, ∃ n, Mesh.Square (Mesh.count B n + -a)) :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ cb_target K e ∧ hr_bounded (Links K) e f ∧ hr_listed X := by
  letI := Cplx.field real
  let cl : Listing (Cplx B) :=
    ⟨fun p => (l.prod l).encode (p.re,p.im),
     fun n => let p := (l.prod l).decode n; ⟨p.1,p.2⟩,
     fun p => congrArg (fun q : B × B => (Cplx.mk q.1 q.2 : Cplx B))
       ((l.prod l).back (p.re,p.im))⟩
  obtain ⟨r,g⟩ := ReflectionExamples.model_frame (Cplx B)
  obtain ⟨heat,asym⟩ := (PolarLift.polar_heat_lift r (PolarLift.polar_model_axis (Cplx B))).mpr
    ⟨(PolarLift.polar_lift_iff _).mpr (PhaseGrowth.complexification B real),
      cb_field_sign real sign⟩
  obtain ⟨S,v⟩ := cu_run r heat asym (cl.prod cl).encode (cl.prod cl).back
  have st : Start (Concise.ClaudeModel.Q : Pt (Cplx B) → Pt (Cplx B) → Prop) pe pf po :=
    model_start
  obtain ⟨t,ht⟩ := root
  have d := cb_field_target _ (cb_field_lift real t ht)
  exact ⟨_,_,_,_,_,_,S,v,(cb_image_of r g st.1.spine).mpr ((cb_image_start st).mp d),
    hr_field real bound g,hr_listing_of (cl.prod cl)⟩

theorem hr_with :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ cb_target K e ∧ hr_bounded (Links K) e f ∧ hr_listed X := by
  let T := cu_series cu_floor
  exact @hr_history_field T.Limit T.model (fun _ => rfl) cu_unconditional.2
    cu_unconditional.1 ⟨T.key,T.put,T.put_key⟩ (hr_tower cu_floor)

#print axioms hr_history_field
#print axioms hr_with
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
