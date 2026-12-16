import NativeAxialSelectionReading
import NativeAxialSelectionAction

/-! Read the generator set directly from the ternary table, without supplying the marks, a signed kernel, or an orientation. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def TablePhase (A : X → X → X → Prop) (x : X) :=
  ∃ o e, TableCentre A o ∧ TableOne A e ∧ Radial (Mutual A) e x ∧ EquilateralAt A e o x

theorem move_generator (d : Equivalent Q P) (e i : X) :
    Generator Q e i ↔ Generator P e i := by
  have w (x a : X) : Flow.SquareNorm Q e x a ↔ Flow.SquareNorm P e x a :=
    exists_congr fun _ => and_congr (d.star e x _) (d.times e _ x a)
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr (d.star e _ _)
      (and_congr Iff.rfl (and_congr (d.minus e _ _ _) (and_congr (d.star e _ _)
        (and_congr (w _ _) (and_congr (w _ _) (d.times e _ _ _))))))

theorem move_phase_tests (g : PhaseTests Q e f o) (d : Equivalent Q P) :
    PhaseTests P e f o := by
  obtain ⟨t,i,u⟩ := phase_tests_iff.mp g
  exact phase_tests_iff.mpr ⟨move_tests t d,i,(move_generator d _ _).mp u⟩

theorem table_triangle (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) (x : X) :
    TablePhase A x ↔ Radial Q e x ∧ EquilateralAt A e o x := by
  have eq := (mutually_presented h vA).radial e x
  constructor
  · rintro ⟨a,b,k,u,r,v⟩
    obtain rfl := (centre_iff h vA a).mp k
    obtain rfl := (table_one h vA b).mp u
    exact ⟨eq.mpr r,v⟩
  exact fun ⟨r,t⟩ => ⟨o,e,(centre_iff h vA o).mpr rfl,(table_one h vA e).mpr rfl,eq.mp r,t⟩

theorem table_phase_image (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) (x : X) :
    TablePhase A x ↔ PhaseImage Q e x :=
  (table_triangle h vA x).trans (phase_reading h vA).symm

theorem table_generator (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (s : RadialProbe Q e) (x : X) : TablePhase A x ↔ Generator Q e x :=
  (table_triangle h vA x).trans
    (generator_readout h vA ((radial_probe_iff h vA).mp s)).symm

#print axioms TablePhase
#print axioms move_generator
#print axioms move_phase_tests
#print axioms table_triangle
#print axioms table_phase_image
#print axioms table_generator
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
