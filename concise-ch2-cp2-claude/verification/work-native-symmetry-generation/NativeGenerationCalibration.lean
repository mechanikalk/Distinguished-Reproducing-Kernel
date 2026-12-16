import NativeGenerationChart
import NativeGenerationEquator
import NativeGenerationRescale

/-! Local tests for the labels of a *whole* table over the projective
relation. Neither the power nor the phase is an input to these tests. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

def Calibration (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) (b : Bool) :=
  HitRule Q K ∧ SilentRule Q K ∧ LineAxis Q e K ∧ Curve Q e (Chart Q e K b)

variable (m : Mobile Q e f i)
include m

theorem calibration_iff (b : Bool) : Calibration Q e K b ↔ Agree K (Dual Q e b) := by
  have h := chart_exact (K:=K) m.panel b
  exact (and_congr Iff.rfl (and_congr Iff.rfl
    ((and_congr Iff.rfl (curve_iff m)).trans h))).trans (calibrate_probes m.panel b).symm

theorem calibration_channel (ch : Flow.Channel Q e A) (b : Bool) :
    Calibration Q e K b ↔ Agree K (Flow.Signed A b) := by
  have g := (m.read ch).arithmetic.signed b
  exact (calibration_iff m b).trans
    ⟨fun a x y z => (a x y z).trans (g x y z).symm,fun a x y z => (a x y z).trans (g x y z)⟩

/-- Starting from either reading, a single successful equator test
forces exactly two candidates in both readings, with opposite signs. -/
theorem candidates (ch : Flow.Channel Q e A) (test : Equator A j) :
    ∃ k, Opposite Q e f j k ∧ j≠k ∧
      ∀ B, Flow.Channel Q e B → ∀ x, Equator B x ↔ x=j ∨ x=k := by
  have t := (equator_iff m ch).mp test
  obtain ⟨k,opp,ne,other,_⟩ := Direction.two_orientations t m.bootstrap.clean
  refine ⟨k,opp,ne,fun _ channel x => (equator_iff m channel).trans
    ⟨turning_cases t opp,?_⟩⟩
  rintro (rfl|rfl)
  · exact t
  · exact other

theorem selected_by_reading (ch : Flow.Channel Q e A) (b : Bool) :
    Equator A j ↔ ∃ S, TableSelected (Flow.Signed A b) S ∧ S e j :=
  equator_selection m ch b ((m.read ch).arithmetic.signed b)

#print axioms Calibration
#print axioms calibration_iff
#print axioms calibration_channel
#print axioms candidates
#print axioms selected_by_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
