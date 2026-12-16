import ReadingEntry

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

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- At a self-reading the second component vanishes for every generator. -/
theorem real_coordinates (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (gj : Generator Q e j) (ax : Readings.Reading A x x)
    (xj : Projective.times Q e x j y) :
    Readings.Reading A y o ∧ ∀ a b, Readings.Reading A x a → Readings.Reading A y b → a=x ∧ b=o := by
  have p := h.spine
  obtain ⟨i,aj,ji,s⟩ := generator_phase p h.anchor ab gj
  have u := (reading_self_iff h g).mp ax
  have d : Cartesian Q e f i x x o :=
    ⟨u,adjoint_zero p,o,p.times_zero_right aj.1,
     (Seed.moves p.incidence p.moves).plus_zero u.1 p.origin⟩
  have sum := (Seed.moves p.incidence p.moves).commute p.origin s
  have eq {a b : X} : Cartesian Q e f i x a b ↔ HalfTrace Q e f x a ∧ HalfTrace Q e f y b :=
    Cartesian.components p ab (aj.reverse p) (ab ji) sum
    ((p.incidence.projective_times p.moves _ _ _).mp xj)
  exact ⟨(reading_iff h g).mpr (eq.mp d).2,fun _ _ a b =>
    Cartesian.unique p ab (phase_reverse p aj ji s)
      (eq.mpr ⟨(reading_iff h g).mp a,(reading_iff h g).mp b⟩) d⟩

theorem replace_real (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (ax : Readings.Reading A x x) (ay : Readings.Reading A y y)
    (see : Readings.Observed Q e A U x) (change : Readings.Recurs Q e A U x → Readings.Recurs Q e A U y) :
    Readings.Observed Q e A U y := by
  obtain ⟨j,_,a,b,gj,xj,ra,u,rb,v⟩ := see
  obtain ⟨rfl,rfl⟩ := (real_coordinates h ab g gj ax xj).2 a b ra rb
  obtain ⟨_,aj,_⟩ := generator_phase h.spine h.anchor ab gj
  obtain ⟨_,mul⟩ := h.spine.product ((reading_self_iff h g).mp ay).1 aj.radial
  have yj := (h.spine.incidence.projective_times h.spine.moves _ _ _).mpr mul
  exact ⟨j,_,_,_,gj,yj,ay,change u,(real_coordinates h ab g gj ay yj).1,v⟩

#print axioms real_coordinates
#print axioms replace_real
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
