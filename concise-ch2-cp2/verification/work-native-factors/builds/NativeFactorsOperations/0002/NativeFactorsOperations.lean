import NativeFactorsDecode

/-! The decoder takes a measurement graph alone. It returns both graphs, the opposite sign and all six operation graphs. -/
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

structure MeasuredArithmetic (Q : X → X → Prop) (e f o : X) (K A : X → X → X → Prop) : Prop where
  source : Measures A K
  plane : PlaneArithmetic Q e f o
  partner : Agree (MeasureRead A LiftPartner) (Dual Q e false)
  quadrance : Agree (MeasureRead A RowQuadrance) (RowQuadrance Q e f o)
  spread : Agree (MeasureRead A RowSpread) (RowSpread Q e f o)
  plus : Agree (MeasureRead A FactorPlus) (FactorPlus Q e f o)
  minus : Agree (MeasureRead A FactorMinus) (FactorMinus Q e f o)
  times : Agree (MeasureRead A FactorTimes) (FactorTimes Q e f o)
  powers : Agree (MeasureRead A FactorPower) (FactorPower Q e f o)
  both : Agree (MeasureRead A FactorBoth) (FactorBoth Q e f o)
  either : Agree (MeasureRead A FactorEither) (FactorEither Q e f o)
  inverse : ∀ x y, MeasureInverse A x y ↔ FactorTimes Q e f o x y e
  unique : ∀ x, Radial Q e x → ¬ Origin Q x →
    ∃ y, MeasureInverse A x y ∧ MeasureInverse A y x ∧ ∀ z, MeasureInverse A x z ∨ MeasureInverse A z x → z=y


theorem Reconstructs.measure_arithmetic (h : Reconstructs Q e f o K) (v : RowGraph Q e f o A) :
    MeasuredArithmetic Q e f o K A := by
  have r := h.from_graph v
  have c := r.recovered.frame
  have read {op : (X → X → Prop) → X → X → X → X → X → X → Prop} {L}
      (g : Agree (ChartRead A op) L) : Agree (MeasureRead A op) L :=
    fun x y z => (measure_read c op x y z).trans (g x y z)
  have inv (x y : X) : MeasureInverse A x y ↔ RowInverse A x y :=
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr (measure_frames c) Iff.rfl
  refine ⟨h.measures.mpr v,(factor_geometry (direct_dual.mp h).1).arithmetic,
    fun x y z => (measure_partner c x y z).trans (r.recovered.partner x y z),
    read r.quadrance,read r.spread,read r.plus,read r.minus,read r.times,
    read r.powers,read r.both,read r.either,fun x y => (inv x y).trans (r.inverse x y),?_⟩
  intro x rx nx
  obtain ⟨_,a,b,u⟩ := r.unique x rx nx
  exact ⟨_,(inv _ _).mpr a,(inv _ _).mpr b,fun z k =>
    u z (k.imp (inv _ _).mp (inv _ _).mp)⟩

theorem measured_model (f : ChartFrame A e i o) (v : RowGraph (Flow.Contact A) e i o A) :
    Reconstructs (Flow.Contact A) e i o (MeasureRead A LiftTable) :=
  let g := chart_model f.2.start
  g.replace (fun x y z => (measure_volume f x y z).trans ((g.from_graph v).recovered.compact x y z))

theorem measured_bootstrap : LiveReading A ∧ MeasureReturn A ↔
    ∃ e f o, MeasuredArithmetic (Flow.Contact A) e f o (MeasureRead A LiftTable) A := by
  refine ⟨fun ⟨l,t⟩ => ?_,fun ⟨_,_,_,r⟩ => ⟨r.source.1,r.source.2.1⟩⟩
  obtain ⟨_,_,_,f,v⟩ := t.decode l
  exact ⟨_,_,_,(measured_model f v).measure_arithmetic v⟩

theorem measurement_datum (t : Measures A K) : ∃ e f o, Datum K e f o := by
  obtain ⟨_,_,_,f,v⟩ := t.2.1.decode t.1
  have g := measured_model f v
  have r := g.replace (fun x y z => (t.2.2 x y z).symm)
  exact ⟨_,_,_,self_consistent.mp (r.under r.both.1)⟩

#print axioms MeasuredArithmetic
#print axioms Reconstructs.measure_arithmetic
#print axioms measured_model
#print axioms measured_bootstrap
#print axioms measurement_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
