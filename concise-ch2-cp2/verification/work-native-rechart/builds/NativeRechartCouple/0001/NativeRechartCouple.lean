import NativeRechartRead
import NativeRechartReverse

/-! The two signs of the kernel determine one another over the recovered contact geometry. The chart composition law holds for the input labels themselves. -/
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

def ChartCouple (K L : X → X → X → Prop) (e f o : X) :=
  LocalCharts K e f o ∧ Agree L (Predecessor (Touches K o) e f o K)

theorem ChartFixed.cocycle (w : ChartFixed K e f o) :
    ChartCocycle (Touches K o) e f o K :=
  fun r d a b c => chart_cocycle w.strip.test r d
    ((w.2 _ _ _).mp a) ((w.2 _ _ _).mp b) ((w.2 _ _ _).mp c)

theorem ChartFixed.reverse (w : ChartFixed K e f o) :
    Agree (Predecessor (Touches K o) e f o K) (ReverseValue (KernelEdges K) e K) := by
  have r := w.model
  have d := r.both.1
  exact fun x y z => (predecessor_agree w.2 _ _ _).trans
    ((chart_partner w.strip.test _ _ _).trans
      ((d.dual e false x y z).trans ((r.under d).both.2.2 x y z).symm))

theorem chart_closure : ChartCouple K L e f o ↔ Polar.Closure K L e f o := by
  refine Iff.trans ?_ matched_iff
  constructor
  · rintro ⟨g,d⟩
    have w := local_charts.mp g
    exact ⟨self_consistent.mpr (chart_datum.mp w),fun x y z => (d x y z).trans (w.reverse _ _ _)⟩
  rintro ⟨g,d⟩
  have w := chart_datum.mpr (self_consistent.mp g)
  exact ⟨local_charts.mpr w,fun x y z => (d x y z).trans (w.reverse _ _ _).symm⟩

theorem ChartCouple.reverses (d : ChartCouple K L e f o) :
    Agree (Successor (Touches K o) e f o L) K := by
  have w := local_charts.mp d.1
  have l : Agree L (ChartPartner (Touches K o) e f o) :=
    fun _ _ _ => (d.2 _ _ _).trans (predecessor_agree w.2 _ _ _)
  exact fun _ _ _ => (successor_agree l _ _ _).trans
    ((successor_partner w.strip.test _ _ _).trans (w.2 _ _ _).symm)

#print axioms ChartCouple
#print axioms ChartFixed.cocycle
#print axioms ChartFixed.reverse
#print axioms chart_closure
#print axioms ChartCouple.reverses
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
