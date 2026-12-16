import ReturnInvariant
import ReturnTrace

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

/- Reproducing the correspondences on all three slots is exactly the
   double negation of existence of a cell that returns its second input. -/
theorem double_repeat_iff (r : ReturnsAt (Entries F) e f o) (cp : Copies F e o t)
    (read : RankTest.Readout F e o U) :
    let K := Entries F
    let S := Redo K e U
    (∀ D, Corresponds D S S ↔ Corresponds D K K) ↔ ¬ ¬ (∃ x y, S x y y) :=
  (correspond_iff r cp read).trans
    ((shadow_iff r cp read).symm.trans (lift_neg (repeat_iff F r cp read)).symm)

/- Stability is local to this one existential proposition on S.
   The forward implication constructs it from an actual witness. -/
theorem upgrade_iff (r : ReturnsAt (Entries F) e f o) (cp : Copies F e o t)
    (read : RankTest.Readout F e o U) :
    let K := Entries F
    let S := Redo K e U
    Agree K S ↔ (∀ D, Corresponds D S S ↔ Corresponds D K K) ∧
      ((¬ ¬ (∃ x y, S x y y)) → ∃ x y, S x y y) := by
  intro K S
  have motion := double_repeat_iff r cp read
  have cell := repeat_iff F r cp read
  constructor
  · intro eq
    have w := cell.mpr eq
    exact ⟨motion.mpr (fun no => no w),fun _ => w⟩
  rintro ⟨sym,stable⟩
  exact cell.mp (stable (motion.mp sym))

theorem restart_iff (r : ReturnsAt (Entries F) e f o) (cp : Copies F e o t)
    (read : RankTest.Readout F e o U) :
    let K := Entries F
    let S := Redo K e U
    (∃ j V, MotionTest.Trace (Links S) j V) ↔
      (∀ D, Corresponds D S S ↔ Corresponds D K K) ∧
      ((¬ ¬ (∃ x y, S x y y)) → ∃ x y, S x y y) :=
  (next_iff F r cp read).trans (upgrade_iff r cp read)

#print axioms double_repeat_iff
#print axioms upgrade_iff
#print axioms restart_iff

end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
