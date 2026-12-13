import NativeRechartMeasure
import NativeRechartRepeat

/-! The two projections of row transport agree with the projective metric prior to scalar commutation. Either entire graph regenerates both readings and the operations. -/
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

theorem rows_projective (h : ChartSample Q e f o) (x y q t : X) :
    RowMeasure Q e f o x y q t ↔ Projective.metric Q e true x y q t :=
  (row_measure h.spine h.anchor x y q t).trans
    (read_gram h.spine h.anchor (near_form h.spine) x y q t)

theorem row_values (h : ChartSample Q e f o) (x y : X) :
    ∃ q t, RowMeasure Q e f o x y q t ∧ PointShift Q o t q e ∧
      ∀ u v, RowMeasure Q e f o x y u v → u=q ∧ v=t := by
  obtain ⟨q,t,k,u⟩ := (h.values x y).1
  have m := (row_measure h.spine h.anchor x y q t).mpr k
  refine ⟨q,t,m,?_,fun a b g => u a b ((row_measure h.spine h.anchor _ _ _ _).mp g)⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,v⟩ := m
  exact v

theorem row_quadrance (h : ChartSample Q e f o) :
    Agree (RowQuadrance Q e f o) (MotionQ Q e f o) :=
  fun _ _ _ => exists_congr fun _ => row_measure h.spine h.anchor _ _ _ _

theorem row_spread (h : ChartSample Q e f o) :
    Agree (RowSpread Q e f o) (MotionT Q e f o) :=
  fun _ _ _ => exists_congr fun _ => row_measure h.spine h.anchor _ _ _ _

theorem row_graph (h : ChartSample Q e f o) :
    RowGraph Q e f o A ↔ MotionGraph Q e f o A := by
  have swap {L K : X → X → X → Prop} (k : Agree L K) : Agree A L ↔ Agree A K :=
    ⟨fun v x y z => (v x y z).trans (k x y z),fun v x y z => (v x y z).trans (k x y z).symm⟩
  exact or_congr (swap (row_quadrance h)) (swap (row_spread h))

def FromRows (K A : X → X → X → Prop) :=
  ∃ e f o, (∀ x y, ConstantRow K x y ↔ x=o ∧ y=e) ∧
    ChartTest (Touches K o) e f o ∧ RowGraph (Touches K o) e f o A

theorem from_rows : FromRows K A ↔ ChartProjects K A := by
  constructor
  · rintro ⟨_,_,_,c,h,g⟩
    exact ⟨_,_,_,⟨c,h⟩,(row_graph h.1).mp g⟩
  rintro ⟨_,_,_,⟨c,h⟩,g⟩
  exact ⟨_,_,_,c,h,(row_graph h.1).mpr g⟩

theorem rows_arithmetic (h : ChartTest Q e f o) (v : RowGraph Q e f o A) :
    ChartArithmetic Q e f o (ChartVolume Q e f o) A :=
  (chart_model h.start).arithmetic_chart ((row_graph h.1).mp v)

theorem both_rows (h : ChartTest Q e f o) :
    ChartArithmetic Q e f o (ChartVolume Q e f o) (RowQuadrance Q e f o) ∧
    ChartArithmetic Q e f o (ChartVolume Q e f o) (RowSpread Q e f o) ∧
    ¬ Agree (RowQuadrance Q e f o) (RowSpread Q e f o) :=
  ⟨rows_arithmetic h (.inl fun _ _ _ => Iff.rfl),rows_arithmetic h (.inr fun _ _ _ => Iff.rfl),
    fun g => (chart_model h.start).two.2.2.1 (fun x y z => (row_quadrance h.1 x y z).symm.trans
      ((g x y z).trans (row_spread h.1 x y z)))⟩

#print axioms rows_projective
#print axioms row_values
#print axioms row_quadrance
#print axioms row_spread
#print axioms row_graph
#print axioms FromRows
#print axioms from_rows
#print axioms rows_arithmetic
#print axioms both_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
