import NativeRechartCouple

/-! A single quadrance or spread graph recovers both signs, both measurements, and the scalar operations. Inversion is characterized in both orders. -/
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

structure ChartArithmetic (Q : X → X → Prop) (e f o : X) (K A : X → X → X → Prop) : Prop where
  live : LiveReading A
  fixed : ChartReturn A
  frame : ChartFrame A e f o
  compact : Agree (ChartRead A ChartVolume) K
  partner : Agree (ChartRead A ChartPartner) (Dual Q e false)
  test : LocalCharts (ChartRead A ChartVolume) e f o
  quadrance : Agree (ChartRead A MotionQ) (MotionQ Q e f o)
  spread : Agree (ChartRead A MotionT) (MotionT Q e f o)
  plus : Agree (ChartRead A ShiftAdd) (ShiftAdd Q e f o)
  minus : Agree (ChartRead A MotionMinus) (MotionMinus Q e f o)
  times : Agree (ChartRead A CentreMul) (CentreMul Q e f o)
  powers : Agree (ChartRead A MotionPower) (MotionPower Q e f o)
  both : Agree (ChartRead A MotionBoth) (MotionBoth Q e f o)
  either : Agree (ChartRead A MotionEither) (MotionEither Q e f o)
  inverse : ∀ x y, ChartInverse A x y ↔ CentreMul Q e f o x y e
  unique : ∀ x, Radial Q e x → ¬ Origin Q x →
    ∃ y, ChartInverse A x y ∧ ChartInverse A y x ∧ ∀ z, ChartInverse A x z ∨ ChartInverse A z x → z=y


theorem Reconstructs.arithmetic_chart (h : Reconstructs Q e f o K) (v : MotionGraph Q e f o A) :
    ChartArithmetic Q e f o K A := by
  have d := h.decode v
  have c : Agree (ChartRead A ChartVolume) K :=
    fun x y z => (read_volume _ x y z).trans (d.compact _ _ _)
  have r := h.replace c
  have t := local_charts.mpr (chart_fixed.mpr
    (symmetry_test.mpr (transpose_model.mpr (r.under r.both.1))))
  have swap (op : (X → X → Prop) → X → X → X → X → X → X → Prop) {L} (k : Agree (FromCells A op) L) :
      Agree (ChartRead A op) L :=
    fun x y z => (chart_read _ _ x y z).trans (k _ _ _)
  refine ⟨d.live,chart_return.mpr d.fixed,chart_frame.mpr d.frame,c,
    fun x y z => (read_partner _ x y z).trans (d.partner _ _ _),t,
    swap _ d.quadrance,swap _ d.spread,swap _ d.plus,swap _ d.minus,
    swap _ d.times,swap _ d.powers,swap _ d.both,swap _ d.either,
    fun x y => (chart_inv _ x y).trans (d.inverse _ _),?_⟩
  intro x rx nx
  obtain ⟨y,a,b,u⟩ := d.unique x rx nx
  exact ⟨y,(chart_inv _ _ _).mpr a,(chart_inv _ _ _).mpr b,
    fun z k => u z (k.imp (chart_inv _ _ _).mp (chart_inv _ _ _).mp)⟩

theorem live_chart : LiveReading A ∧ ChartReturn A ↔
    ∃ e f o, ChartArithmetic (Flow.Contact A) e f o (ChartRead A ChartVolume) A := by
  refine ⟨fun ⟨l,g⟩ => ?_,fun ⟨_,_,_,d⟩ => ⟨d.live,d.fixed⟩⟩
  obtain ⟨e,f,o,m,v⟩ := cell_fixed.mp ⟨l,chart_return.mp g⟩
  have r := reading_frame m v
  have h : Reconstructs (Flow.Contact A) e f o (FromCells A MovementCell) :=
    direct_dual.mpr ⟨motion_test.mp m,r.read _ _ (fun s => movement_cell s.1.spine)⟩
  exact ⟨_,_,_,(h.replace (read_volume A)).arithmetic_chart v⟩

#print axioms ChartArithmetic
#print axioms Reconstructs.arithmetic_chart
#print axioms live_chart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
