import BoundMark
/-! The scalar cone of the constructed countable complex plane admits
    witnessed bounds. The construction uses only the natural bounds
    already proved on its ground tower. -/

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
open NativeIncidenceDiagram.LocalBook.Profile.Flow
open Release

/-- The square norm of a complex coordinate is real. If its real
    upper bound is n, the ground square root of the difference
    supplies exactly the residual required by NormBelow. -/
theorem complex_mark {F : Type} [Fld F] (fix : ∀ x : F, x†=x)
    (bound : ∀ x : F, ∃ n, Mesh.Square (Mesh.count F n + -x)) :
    letI := Cplx.field fix
    ∀ {P : Pt (Cplx F) → Pt (Cplx F) → Prop}, Equivalent Q P →
      ∀ x, SquareValue P pe pf x →
      ∃ n : Nat, Mark P pe (Cplx.ofReal (Mesh.count F n),𝟘) ∧
        NormBelow P pe pf x (Cplx.ofReal (Mesh.count F n),𝟘) := by
  letI := Cplx.field fix
  intro P eq x sx
  have d := model_tests (Cplx F)
  obtain ⟨v,w,adj,mul⟩ := sx
  have av := (gap_adjoint d eq _ _).mpr adj
  obtain ⟨u,rfl⟩ := (model_axis_iff v).mp av.radial
  obtain rfl := (model_adjoint_iff u w).mp av
  obtain rfl := (model_times_iff u u† x).mp ((gap_times d eq _ _ _).mpr mul)
  have re : u*u† = Cplx.ofReal (Cplx.norm u) := Cplx.norm_eq u
  rw [re]
  obtain ⟨n,t,slack⟩ := bound (Cplx.norm u)
  have real : (Cplx.ofReal t)† = Cplx.ofReal t := Cplx.ext rfl neg_zero
  have star := (gap_adjoint d eq _ _).mp (model_adjoint (Cplx.ofReal t))
  rw [real] at star
  have add := Mesh.draw_plus fix (Cplx.norm u) (t*t) P eq
  have value : Cplx.norm u + t*t = Mesh.count F n := by
    rw [slack,add_left_comm,addN,add0]
  rw [value] at add
  exact ⟨n,Mesh.mark_count fix eq n,_,⟨_,_,star,Mesh.stream_times fix t t P eq⟩,add⟩

/-- This bound is witnessed even though the complex tower fails the
    full script return law. It uses neither Markov's principle nor LPO. -/
theorem Euclid.mark_bound :
    let P := Links (Entries (compactPoint (F:=Euclid.Complex)))
    ∀ x, SquareValue P pe pf x → ∃ n, Mark P pe n ∧ NormBelow P pe pf x n := by
  intro P x sx
  obtain ⟨_,m,le⟩ := complex_mark Euclid.stable Euclid.bounded
    (ReflectionExamples.model_frame Euclid.Complex).2 x sx
  exact ⟨_,m,le⟩

#print axioms complex_mark
#print axioms Euclid.mark_bound
end Concise.FieldModel
