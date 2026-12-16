import ReturnCubicLineRecord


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
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis
open Concise.FieldModel Concise.ClaudeModel

/-- A cube root on the ground line gives a self-adjoint witness
    on the very same table that supports the growth history. -/
theorem ge_second_field {B : Type} [Fld B] (real : ∀ a : B, Fld.conj a = a)
    (sign : ∀ a : B, (∃ b, b*b=a) ∨ (∃ b, b*b= -a))
    (root : ∃ x : B, x*x*x = Fld.one + Fld.one) (l : Listing B) :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (A : Nat → X → Prop),
      cu_history K L e f o A ∧ ∃ x y d, Adjoint (Links K) e f x x ∧
        Times (Links K) e f x x y ∧ Times (Links K) e f y x d ∧ Plus (Links K) e f e e d := by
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
  obtain ⟨A,v⟩ := cu_run r heat asym (cl.prod cl).encode (cl.prod cl).back
  obtain ⟨t,ht⟩ := root
  let u := Cplx.ofReal t
  have fixed : Fld.conj u = u := Cplx.ext rfl Fld.neg_zero
  have adj := (gap_adjoint (model_tests (Cplx B)) g _ _).mp (model_adjoint u)
  rw [fixed] at adj
  refine ⟨_,_,_,_,_,_,A,v,_,_,_,adj,Mesh.ray_times g u u,Mesh.ray_times g (u*u) u,?_⟩
  have cube : u*u*u = Fld.one + Fld.one := cb_field_lift real t ht
  rw [cube]
  exact Mesh.ray_plus g Fld.one Fld.one

/-- The ordered closure of the cubic extension realizes this witness. -/
theorem ge_second :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (A : Nat → X → Prop),
      cu_history K L e f o A ∧ ∃ x y d, Adjoint (Links K) e f x x ∧
        Times (Links K) e f x x y ∧ Times (Links K) e f y x d ∧ Plus (Links K) e f e e d := by
  let T := cu_series cu_floor
  exact @ge_second_field T.Limit T.model (fun _ => rfl) cu_unconditional.2
    cu_unconditional.1 ⟨T.key,T.put,T.put_key⟩

#print axioms ge_second_field
#print axioms ge_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
