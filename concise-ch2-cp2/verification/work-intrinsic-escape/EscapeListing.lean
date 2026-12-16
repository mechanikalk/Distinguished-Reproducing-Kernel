import EscapeDigit
import EscapeStationary
import EscapeRun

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
namespace Escape

variable {P : Pt Extension → Pt Extension → Prop}

/- At each stage n, the interval excludes the n-th listed real
   coordinate. A particular later mark suffices to test this. -/
theorem misses_listed (eq : Equivalent Q P) (v : Nat → Ground)
    {U : Pt Extension → Pt Extension → Prop}
    (read : ∀ m, U (realPt (num m)) (realPt (sample (chooseDigit v) m)))
    (x : Pt Extension) (hx : Intersects P pe U x) (n : Nat) : x.1.re ≠ v n := by
  intro same
  let d := den (n+1)
  let m := 4*(d*d)+(n+1)
  have late : n+1 ≤ m := Nat.le_add_left _ _
  have big : 4*(d*d) < m+1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  obtain ⟨a,h⟩ := meeting_square eq hx m _ (read m)
  rw [addA,same] at h
  exact diagonal_step v n late big (sq_add sq_prod sq_prod) h

theorem escape_listing (eq : Equivalent Q P) (v : Nat → Ground) :
    ∃ U, PairedRun P pe pf U ∧
      (∀ n, U (realPt (num n)) (realPt (sample (chooseDigit v) n))) ∧
      ∀ x, Intersects P pe U x → ∀ n, x.1.re ≠ v n := by
  obtain ⟨U,run,u⟩ := rational_run eq (leftEnd (chooseDigit v)) den den_pos
    (sample (chooseDigit v)) (sample_num _) (sample_speed _ (digit_cap v))
  exact ⟨U,run,u,misses_listed eq v u⟩

theorem escape_run (eq : Equivalent Q P) :
    ∃ U, PairedRun P pe pf U ∧ ∀ x, ¬ Intersects P pe U x := by
  obtain ⟨U,run,_,avoid⟩ := escape_listing eq groundListing.decode
  exact ⟨U,run,fun x hit => avoid x hit (groundListing.encode x.1.re)
    (groundListing.back _).symm⟩

#print axioms misses_listed
#print axioms escape_listing
#print axioms escape_run
end Escape
end Concise.FieldModel
