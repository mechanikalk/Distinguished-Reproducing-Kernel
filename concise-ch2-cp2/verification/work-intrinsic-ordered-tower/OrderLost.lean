import OrderStream
import OrderMeet
import OrderDigits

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
namespace Mesh
variable {F : Type} [Fld F]
open Concise.FieldModel.Escape (den den_step den_pos den_big leftEnd left_step moveDigit move_rule)

/- Any list of scalar coordinates can be avoided by one printed
   rational run. No completeness or coverage theorem is used. -/
theorem outside (fix : ∀ x : F, x†=x) (dec : ∀ x : F, Decidable (Square x)) :
    letI := Cplx.field fix
    ∀ {P : Pt (Cplx F) → Pt (Cplx F) → Prop}, Equivalent Q P → ∀ v : Nat → F,
      ∃ U, PairedRun P pe pf U ∧
        ∀ x, Intersects P pe U x → ∀ n, x.1.re ≠ v n := by
  letI := Cplx.field fix
  intro P eq v
  let pick := chooseDigit dec v
  obtain ⟨U,run,samples⟩ := rational_run fix eq (leftEnd pick) den den_pos
    (sample F pick) (sample_num fix pick) (sample_speed fix pick (digit_cap dec v))
  refine ⟨U,run,?_⟩
  intro x hit n same
  let d := den (n+1)
  let m := 4*(d*d)+(n+1)
  have late : n+1 ≤ m := Nat.le_add_left _ _
  have big : 4*(d*d) < m+1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  obtain ⟨a,h⟩ := meeting_square fix eq hit m _ (samples m)
  rw [addA,same] at h
  exact avoid fix dec v n late big (sq_add fix sq_prod sq_prod) h

theorem missing (fix : ∀ x : F, x†=x) (dec : ∀ x : F, Decidable (Square x))
    (l : Listing F) :
    letI := Cplx.field fix
    ∀ {P : Pt (Cplx F) → Pt (Cplx F) → Prop}, Equivalent Q P →
      ∃ U, PairedRun P pe pf U ∧ ¬ ∃ x, Intersects P pe U x := by
  letI := Cplx.field fix
  intro P eq
  obtain ⟨U,src,skip⟩ := outside fix dec eq l.decode
  exact ⟨U,src,fun ⟨x,meet⟩ => skip x meet (l.encode x.1.re) (l.back _).symm⟩

#print axioms outside
#print axioms missing
end Mesh
end Concise.FieldModel
