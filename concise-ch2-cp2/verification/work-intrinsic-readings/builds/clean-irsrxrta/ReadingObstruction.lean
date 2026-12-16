import ReadingSign
import ReadingCompare
import ReadingSeparate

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- No assumption about infinite readings or completion enters this result. -/
theorem order_of_tests (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (twin : TwinRepresentative Q e f) (dist : Distinguishes Q e A) :
    Comparable Q e A := by
  have h := d.1.geometry
  have ab : Abelian Q e f := dilation_order h.spine h.anchor d.2
  have m₀ := twin_mobile d twin
  exact distinguishes_comparable h g ab m₀ (fun ax det => determines_sign h ab m₀ ax det) dist

theorem origin_shadow (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (twin : TwinRepresentative Q e f) (a : Reading A x x) (no : ¬ Compares Q e o x) :
    x≠o ∧ (∀ s t, Continuity.SignedRatio Q e s → Flow.Positive Q e t →
      Flow.Ball Q e s x t → Flow.Ball Q e s o t) ∧ ¬ Distinguishes Q e A := by
  have h := d.1.geometry
  have ab : Abelian Q e f := dilation_order h.spine h.anchor d.2
  have m₀ := twin_mobile d twin
  have ax := (reading_self_iff h g).mp a
  have gap := m₀.panel.moves.commute h.spine.origin
    (m₀.panel.moves.plus_zero ax.1 h.spine.origin)
  have bad : ¬ NormSign Q e f x := fun sign =>
    no ((norm_compare_gap h.spine h.anchor m₀ gap).mpr sign)
  refine ⟨?_,fun _ _ rs pt v => (reading_sign_ball h ab m₀ ax rs pt v).resolve_right bad,?_⟩
  · intro eq
    exact bad (norm_zero h.spine (eq.symm ▸ h.spine.origin))
  intro dist
  exact order_of_tests d g twin dist o x ((reading_self_iff h g).mpr (adjoint_zero h.spine)) a no

#print axioms order_of_tests
#print axioms origin_shadow
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
