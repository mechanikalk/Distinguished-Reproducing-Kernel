import ExtendBounds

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

namespace ExtensionTest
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

open NativeIncidenceDiagram (IntegerTerm PointNear)

/- On the two rows, Boolean Markov alone promotes each bound search.
   No principle for choosing a sequence of binary answers is needed. -/
theorem row_markov (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (two : TwoRows F e o)
    (mp : ∀ bits : Nat → Bool, ¬ ¬ (∃ n, bits n=true) → ∃ n, bits n=true) :
    let P := Links (Entries F)
    ∀ x, SquareValue P e f x → ∃ t, Positive P e t ∧ NormBelow P e f x t := by
  intro P x sx
  obtain ⟨bits,live,hit⟩ := square_bits F r two x sx
  refine hit.mp (mp bits ?_)
  intro never
  apply live
  intro n
  cases h : bits n with
  | false => rfl
  | true => exact False.elim (never ⟨_,h⟩)

/- Under the full test the reverse implication uses the stopped
   readout and the projected inverse of the difference. -/
theorem bounds_iff_markov (F : X → X → X) (s : OrbitTest.Test F e f o) :
    let P := Links (Entries F)
    (∀ x, SquareValue P e f x → ∃ t, Positive P e t ∧ NormBelow P e f x t) ↔
    ∀ bits : Nat → Bool, ¬ ¬ (∃ n, bits n=true) → ∃ n, bits n=true := by
  intro P
  have r := (ReflectionTest.local_iff F).mp s.1
  refine ⟨?_,row_markov F r (lift_two F r s.2)⟩
  intro bound bits live
  have full := (OrbitTest.criterion F).mp s
  rcases symmetry_lpo F full (fun x _ => bound x) bits with all|hit
  · exact False.elim (live fun ⟨n,h⟩ => Bool.noConfusion ((all n).symm.trans h))
  exact hit

theorem bounds_iff_search (F : X → X → X) (s : OrbitTest.Test F e f o) :
    let P := Links (Entries F)
    (∀ x, SquareValue P e f x → ∃ t, Positive P e t ∧ NormBelow P e f x t) ↔
    ∀ bits : Nat → Bool, (∀ n, bits n=false) ∨ ∃ n, bits n=true := by
  intro P
  refine ⟨fun bound => symmetry_lpo F ((OrbitTest.criterion F).mp s) (fun x _ => bound x),?_⟩
  intro lpo
  apply (bounds_iff_markov F s).mpr
  intro bits live
  rcases lpo bits with all|hit
  · exact False.elim (live fun ⟨n,h⟩ => Bool.noConfusion ((all n).symm.trans h))
  exact hit

theorem disjoint_iff_markov (F : X → X → X) (s : OrbitTest.Test F e f o) :
    let P := Links (Entries F)
    (∀ x y, Radial P e x → Radial P e y → x ≠ y →
      ∃ a, Positive P e a ∧ ∀ u, Radial P e u → Ball P e u x a → Ball P e u y a → False) ↔
    ∀ bits : Nat → Bool, ¬ ¬ (∃ n, bits n=true) → ∃ n, bits n=true := by
  have r := (ReflectionTest.local_iff F).mp s.1
  exact (bounds_iff_disjoint F r (two_cover F r (lift_two F r s.2))).symm.trans
    (bounds_iff_markov F s)

theorem disjoint_iff_search (F : X → X → X) (s : OrbitTest.Test F e f o) :
    let P := Links (Entries F)
    (∀ x y, Radial P e x → Radial P e y → x ≠ y →
      ∃ a, Positive P e a ∧ ∀ u, Radial P e u → Ball P e u x a → Ball P e u y a → False) ↔
    ∀ bits : Nat → Bool, (∀ n, bits n=false) ∨ ∃ n, bits n=true := by
  have r := (ReflectionTest.local_iff F).mp s.1
  exact (bounds_iff_disjoint F r (two_cover F r (lift_two F r s.2))).symm.trans
    (bounds_iff_search F s)

#print axioms row_markov
#print axioms bounds_iff_markov
#print axioms bounds_iff_search
#print axioms disjoint_iff_markov
#print axioms disjoint_iff_search
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
