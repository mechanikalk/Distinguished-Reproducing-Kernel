import AlignSample
import AlignOperations
import AlignBound

/- Transfer smallness from a single sample at a sufficiently late
   common mark. Separatedness follows from the motion of the planes. -/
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

theorem mobile_of_sweep (h : Three Q e f i) (sw : Sweep Q e) : Mobile Q e f i :=
  mobile_iff.mpr ⟨geometric_iff.mpr (panel_of_three h),(sweep_iff (panel_of_three h)).mp sw⟩

theorem Approx.zero (g : Approx Q e f i R l m j' x p) (h : Three Q e f i) (k : Three R l m j')
    (sw : Sweep Q e) (sv : Sweep R l) (ox : Origin Q x) : Origin R p := by
  have m1 := mobile_of_sweep h sw
  have m2 := mobile_of_sweep k sv
  apply ((continuity_report k).feedback sv).2.2 p
  intro t ht
  obtain ⟨z,ho⟩ := m2.tests.origin
  obtain ⟨a,pa,chain⟩ := close_chain m2 (zero_axis ho) ht
  obtain ⟨C,_,enc⟩ := (Flow.positive_code k a).mp pa
  obtain ⟨b,eb⟩ := encode h C
  have cut := (common_iff_code h k).mpr ⟨C,eb,enc⟩
  have pb := (common_positive h k cut).mpr pa
  obtain ⟨u,v,com,bux,bvp⟩ := g.sample h k pb pa
  have bu := (still_ball m1 ox pb).mp (ball_reverse m1 pb bux)
  have bv := common_bound h k m1 m2 com cut pb bu
  have bvo := ball_reverse m2 pa ((still_ball m2 ho pa).mpr bv)
  exact (still_ball m2 ho ht).mp (ball_reverse m2 ht (chain bvo bvp))

theorem Approx.zero_iff (g : Approx Q e f i R l m j' x p) (h : Three Q e f i) (k : Three R l m j')
    (sw : Sweep Q e) (sv : Sweep R l) : Origin Q x ↔ Origin R p :=
  ⟨g.zero h k sw sv,g.flip.zero k h sv sw⟩

#print axioms mobile_of_sweep
#print axioms Approx.zero
#print axioms Approx.zero_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
