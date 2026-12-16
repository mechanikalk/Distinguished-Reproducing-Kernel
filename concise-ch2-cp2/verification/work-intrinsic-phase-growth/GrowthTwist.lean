import SixOrbit
import EscapeSquares

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Probes (Entries)
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
open SymReturn ActionFrame
open Driven EdgeTest Common
open Temperature Release

namespace PhaseGrowth

/-- The twist changes multiplication away from the ground line.  Each
    squared norm still lies on that line, so a ground square witnessing
    the gap to a natural mark also witnesses it in the twisted plane. -/
theorem twist_bound (bound : ∀ x : Ground, ∃ n, Escape.IsSquare (Escape.num n + -x))
    (t : Ground) (ns : ∀ y : Ground, y*y ≠ -t) :
    letI := Twist.field fixed t ns
    Range.Unique (Entries (compactPoint (F:=Cplx Ground))) := by
  letI := Twist.field fixed t ns
  obtain ⟨law,_⟩ := growing_pair (Cplx Ground)
  apply (Range.unique_bound law).mpr
  intro x sx
  have d := model_tests (Cplx Ground)
  have eq := (ReflectionExamples.model_frame (Cplx Ground)).2
  have p := (move_tests d eq).1.geometry.spine
  have cast_add (a b : Ground) : Cplx.ofReal a + Cplx.ofReal b = Cplx.ofReal (a+b) :=
    Cplx.ext rfl (add0 _)
  have marks (n : Nat) :
      Mark (Links (Entries (compactPoint (F:=Cplx Ground)))) pe (Cplx.ofReal (Escape.num n),𝟘) := by
    induction n with
    | zero => exact .zero p.origin
    | succ n ih =>
      have add := (gap_plus d eq _ _ _).mp
        (model_plus (Cplx.ofReal (Escape.num n)) (Cplx.ofReal 𝟙))
      rw [cast_add] at add
      exact ih.step ((p.incidence.projective_plus p.moves _ _ _).mpr add)
  obtain ⟨v,w,adj,mul⟩ := sx
  have av := (gap_adjoint d eq _ _).mpr adj
  obtain ⟨u,rfl⟩ := (model_axis_iff v).mp av.radial
  obtain rfl := (model_adjoint_iff u w).mp av
  obtain rfl := (model_times_iff u u† x).mp ((gap_times d eq _ _ _).mpr mul)
  have re : u*u† = Cplx.ofReal (Twist.norm t u) := Twist.norm_eq t u
  rw [re]
  obtain ⟨n,z,slack⟩ := bound (Twist.norm t u)
  have real : (Cplx.ofReal z)† = Cplx.ofReal z := Cplx.ext rfl neg_zero
  have star := (gap_adjoint d eq _ _).mp (model_adjoint (Cplx.ofReal z))
  rw [real] at star
  have sq : Cplx.ofReal z * Cplx.ofReal z = Cplx.ofReal (z*z) := by
    change Twist.times t (Cplx.ofReal z) (Cplx.ofReal z) = Cplx.ofReal (z*z)
    apply Cplx.ext <;> dsimp only [Twist.times,Cplx.ofReal] <;> fring
  have mult := (gap_times d eq _ _ _).mp (model_times (Cplx.ofReal z) (Cplx.ofReal z))
  rw [sq] at mult
  have add := (gap_plus d eq _ _ _).mp
    (model_plus (Cplx.ofReal (Twist.norm t u)) (Cplx.ofReal (z*z)))
  have value : Twist.norm t u + z*z = Escape.num n := by
    rw [slack,add_left_comm,addN,add0]
  rw [cast_add,value] at add
  exact ⟨_,marks n,_,⟨_,_,star,mult⟩,add⟩

#print axioms twist_bound
end PhaseGrowth
end Concise.FieldModel
