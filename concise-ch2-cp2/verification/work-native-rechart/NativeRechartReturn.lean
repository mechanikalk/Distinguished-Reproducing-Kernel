import NativeRechartOps

/-! Each graph can be read with no outside labels. The same incidence-row construction returns the two measurements, both signs and all listed scalar operations. -/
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

def RowReturn (A : X → X → X → Prop) :=
  Agree A (ChartRead A RowQuadrance) ∨ Agree A (ChartRead A RowSpread)

def RowInverse (A : X → X → X → Prop) (x y : X) :=
  ∃ e f o, ChartFrame A e f o ∧ FactorTimes (Flow.Contact A) e f o x y e

theorem row_inverse (A : X → X → X → Prop) (x y : X) :
    RowInverse A x y ↔ CellInverse A x y :=
  ⟨fun ⟨_,_,_,r,t⟩ => ⟨_,_,_,chart_frame.mp r,(factor_mul r.2.1 _ _ _).mp t⟩,
    fun ⟨_,_,_,r,t⟩ => ⟨_,_,_,chart_frame.mpr r,(factor_mul (chart_frame.mpr r).2.1 _ _ _).mpr t⟩⟩

theorem row_return : RowReturn A ↔ CellReturn A := by
  have side {K L : X → X → X → Prop} (h : Agree K L) : Agree A K ↔ Agree A L :=
    ⟨fun v x y z => (v x y z).trans (h x y z),fun v x y z => (v x y z).trans (h x y z).symm⟩
  exact or_congr (side (chart_read_change A fun t => row_quadrance t.1))
    (side (chart_read_change A fun t => row_spread t.1))

structure RowArithmetic (Q : X → X → Prop) (e f o : X) (K A : X → X → X → Prop) : Prop where
  recovered : ChartArithmetic Q e f o K A
  fixed : RowReturn A
  quadrance : Agree (ChartRead A RowQuadrance) (RowQuadrance Q e f o)
  spread : Agree (ChartRead A RowSpread) (RowSpread Q e f o)
  plus : Agree (ChartRead A FactorPlus) (FactorPlus Q e f o)
  minus : Agree (ChartRead A FactorMinus) (FactorMinus Q e f o)
  times : Agree (ChartRead A FactorTimes) (FactorTimes Q e f o)
  powers : Agree (ChartRead A FactorPower) (FactorPower Q e f o)
  both : Agree (ChartRead A FactorBoth) (FactorBoth Q e f o)
  either : Agree (ChartRead A FactorEither) (FactorEither Q e f o)
  inverse : ∀ x y, RowInverse A x y ↔ FactorTimes Q e f o x y e
  unique : ∀ x, Radial Q e x → ¬ Origin Q x →
    ∃ y, RowInverse A x y ∧ RowInverse A y x ∧ ∀ z, RowInverse A x z ∨ RowInverse A z x → z=y

theorem Reconstructs.from_graph (r : Reconstructs Q e f o K) (v : RowGraph Q e f o A) :
    RowArithmetic Q e f o K A := by
  have h := (chart_iff.mpr r).1.1
  have m := (row_graph h).mp v
  have d := r.decode m
  have read {op alt : (X → X → Prop) → X → X → X → X → X → X → Prop}
      (same : ∀ {P : X → X → Prop} {a b c}, ChartSample P a b c → Agree (op P a b c) (alt P a b c))
      (g : Agree (FromCells A alt) (alt Q e f o)) :
      Agree (ChartRead A op) (op Q e f o) :=
    fun x y z => (chart_read_change A (fun t => same t.1) x y z).trans
      ((g x y z).trans (same h x y z).symm)
  refine ⟨r.arithmetic_chart m,row_return.mpr d.fixed,
    read (fun s => row_quadrance s) d.quadrance,
    read (fun s => row_spread s) d.spread,
    read (fun s => factor_plus s) d.plus,
    read (fun s => factor_minus s) d.minus,
    read (fun s => factor_mul s) d.times,
    read (fun s => factor_power s) d.powers,
    read (fun s => factor_both s) d.both,
    read (fun s => factor_either s) d.either,
    fun x y => (row_inverse _ x y).trans ((d.inverse x y).trans (factor_mul h _ _ _).symm),?_⟩
  intro x rx nx
  obtain ⟨y,a,b,u⟩ := d.unique x rx nx
  exact ⟨y,(row_inverse _ _ _).mpr a,(row_inverse _ _ _).mpr b,
    fun z k => u z (k.imp (row_inverse _ _ _).mp (row_inverse _ _ _).mp)⟩

#print axioms RowReturn
#print axioms RowInverse
#print axioms row_inverse
#print axioms row_return
#print axioms RowArithmetic
#print axioms Reconstructs.from_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
