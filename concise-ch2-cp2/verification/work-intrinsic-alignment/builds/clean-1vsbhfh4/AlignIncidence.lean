import AlignFraction
import AlignOrigin

/- Incidence is forced simultaneously on all the grids which can be
   matched. Its proof does not require either plane to be exhausted. -/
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

theorem swept_incidence (h : Three Q e f i) (k : Three R l m j') (sw : Sweep Q e) (sv : Sweep R l) :
    EndpointIncidence Q e f i R l m j' := by
  have a := mobile_of_sweep h sw
  have b := mobile_of_sweep k sv
  intro x y p q xp yq
  exact fractions_incidence h k (Approx Q e f i R l m j')
    (fun g => Approx.of_shared h k g) (fun g => g.zero_iff h k sw sv)
    (fun g u => g.add u h k a b) (fun g u => g.mul u h k a b) (fun g => g.star h k a b) xp yq

theorem swept_same_iff (h : Three Q e f i) (k : Three R l m j') (sw : Sweep Q e) (sv : Sweep R l) :
    SameTable Q e f i R l m j' ↔ Receives Q e f i R l m j' ∧ Receives R l m j' Q e f i := by
  apply (same_table_iff_endpoint_incidence h k).trans
  exact ⟨fun g => ⟨g.1,g.2.1⟩,fun g => ⟨g.1,g.2,swept_incidence h k sw sv⟩⟩

variable {T : Y → Y → Y → Prop}

theorem realized_incidence (w : WholeComparison K) (g : RealizesKernel Q e f i K)
    (v : WholeComparison T) (r : RealizesKernel R l m j' T) :
    EndpointIncidence Q e f i R l m j' :=
  swept_incidence g.1 r.1 (realized_sweep w g) (realized_sweep v r)

theorem realized_same_iff (w : WholeComparison K) (g : RealizesKernel Q e f i K)
    (v : WholeComparison T) (r : RealizesKernel R l m j' T) :
    SameTable Q e f i R l m j' ↔ Receives Q e f i R l m j' ∧ Receives R l m j' Q e f i :=
  swept_same_iff g.1 r.1 (realized_sweep w g) (realized_sweep v r)

#print axioms swept_incidence
#print axioms swept_same_iff
#print axioms realized_incidence
#print axioms realized_same_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
