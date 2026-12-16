import ReturnPaired
import ReturnPermutation

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

/- The point under test can be anywhere. Only the actual label is
   required to be axial, which follows from the table itself. -/
theorem atom_cases (r : ReturnsAt (Entries F) e f o) (x y z : X) :
    Entries F x y z ∨ ¬ Entries F x y z :=
  (axis_point_cases r.spine (cell_adjoint F r x y).radial z).imp Eq.symm
    (fun n v => n (Eq.symm v))

theorem regular_atom (r : ReturnsAt (Entries F) e f o) {x y z : X}
    (h : ¬ ¬ Entries F x y z) : Entries F x y z :=
  (atom_cases r x y z).resolve_right h

/- This transfer uses only pointwise double negation and the total
   comparison function. Neither the readout nor a meeting is decided. -/
theorem regular_iff (r : ReturnsAt (Entries F) e f o) (cp : Copies F e o t)
    (read : RankTest.Readout F e o U) :
    let K := Entries F
    Agree K (fun x y z => ¬ ¬ Redo K e U x y z) ↔
      ¬ ¬ (∃ v, Intersects (Links K) e U v) := by
  intro K
  constructor
  · intro eq miss
    exact (eq o e e).mp (r.1.1 e) (fun cell => miss (redo_hit r cell (.inr r.spine.unit)))
  intro nn x y z
  constructor
  · exact fun v no => nn (fun hit => no ((back_on_hit r cp read hit x y z).mp v))
  exact fun h => regular_atom r (fun no =>
    h (fun v => no (no_new_entries F r ((copy_two F r).mp ⟨_,cp⟩) read v)))

theorem shadow_iff (r : ReturnsAt (Entries F) e f o) (cp : Copies F e o t)
    (read : RankTest.Readout F e o U) :
    let K := Entries F
    (¬ ¬ Agree K (Redo K e U)) ↔ Agree K (fun x y z => ¬ ¬ Redo K e U x y z) := by
  intro K
  apply Iff.trans _ (regular_iff r cp read).symm
  exact ⟨fun nn miss => nn (fun eq => miss
      (redo_hit r ((eq o e e).mp (r.1.1 e)) (.inr r.spine.unit))),
    fun nn no => nn (fun hit => no (back_on_hit r cp read hit))⟩

/- A symmetry that fixes the origin cannot lose an existing label.
   If the input is live then all comparisons survive. -/
theorem pass_cell (r : ReturnsAt (Entries F) e f o) (cp : Copies F e o t)
    (read : RankTest.Readout F e o U) {u v w : X}
    (a : x=o → u=o) (b : y=o → v=o) (c : z=e → w=e)
    (step : Entries F x y z → Entries F u v w) :
    Redo (Entries F) e U x y z → Redo (Entries F) e U u v w := by
  intro s
  have h := no_new_entries F r ((copy_two F r).mp ⟨_,cp⟩) read s
  have live (p : ¬ Origin (Links (Entries F)) x ∨ ¬ Origin (Links (Entries F)) y) :=
    (back_on_hit r cp read (redo_hit r s p) u v w).mp (step h)
  rcases nonzero_input r.spine x with ox|nx
  · rcases nonzero_input r.spine y with oy|ny
    · have xa := r.spine.pin ox
      have yb := r.spine.pin oy
      have ze : z=e := h.symm.trans (xa.symm ▸ (show F o y=e from r.1.1 y))
      rw [a xa,b yb,c ze]
      rw [xa,yb,ze] at s
      exact s
    exact live (.inr ny)
  exact live (.inl nx)

#print axioms atom_cases
#print axioms regular_atom
#print axioms regular_iff
#print axioms shadow_iff
#print axioms pass_cell

end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
