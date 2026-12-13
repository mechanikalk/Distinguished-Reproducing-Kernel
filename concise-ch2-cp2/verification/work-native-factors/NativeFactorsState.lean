import NativeFactorsOperations

/-! Recover the data used to generate a live fixed point. The returned coefficient table has the same contacts and is distinct from the lifted table. -/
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

structure FactorsState (K : X → X → X → Prop) (e f o : X) : Prop where
  prior : RechartState K e f o
  admitted : AdmitsLift K e f o
  returned : Agree K (Regrow K)
  stable : Agree K (Stabilized K)
  factors : FactorDatum (DrawFactor (Touches K o) e f o) e f o
  volume : Agree K (LiftTable (Touches K o) e f o)
  different : ¬ Agree K (DrawFactor (Touches K o) e f o)
  common : CommonProbe (Touches K o) (LiftTable (Touches K o) e f o)
  plane : PlaneArithmetic (Touches K o) e f o
  quadrance : Measures (RowQuadrance (Touches K o) e f o) K
  spread : Measures (RowSpread (Touches K o) e f o) K
  exactly : ∀ A, Measures A K ↔ RowGraph (Touches K o) e f o A
  either : ∀ A, Measures A K → MeasuredArithmetic (Touches K o) e f o K A
  unique : ∀ A L, Measures A K → Measures A L → Agree K L

theorem factors_full : FactorsState K e f o ↔ RechartState K e f o := by
  refine ⟨fun w => w.prior,fun r => ?_⟩
  have m := r.prior.test.model
  obtain ⟨s,t⟩ := direct_dual.mp m
  have w := drawn_form s.1.spine
  refine ⟨r,m.admits_lift,m.regrow,regrow_twice m.regrow,factor_recover s w,
    fun x y z => (t x y z).trans (lift_dual s _ _ _).symm,?_,
    (geometry_test.mpr s).2,(factor_geometry s).arithmetic,
    m.measures.mpr (.inl fun _ _ _ => Iff.rfl),m.measures.mpr (.inr fun _ _ _ => Iff.rfl),
    fun _ => m.measures,fun _ v => m.measure_arithmetic (m.measures.mp v),
    fun _ _ => measure_unique⟩
  intro same
  apply first_distinct (pencil_data_iff.mpr (rechart_datum.mp r))
  exact fun x y z => (same x y z).trans ((w _ _ _).trans (m.both.1.form e true x y z))

theorem factors_datum : FactorsState K e f o ↔ Datum K e f o :=
  factors_full.trans rechart_datum

theorem factors_live : LiveReading K ∧ Agree K (Regrow K) ↔ ∃ e f o, FactorsState K e f o :=
  regrow_solution.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    factors_datum.symm)

theorem factors_second (h : LiveReading (Stabilized K)) :
    ∃ e f o, FactorsState (Regrow K) e f o :=
  factors_live.mp (second_live.mp h)

theorem factors_measure : (∃ A, Measures A K) ↔ LiveReading K ∧ Agree K (Regrow K) := by
  refine ⟨fun ⟨_,h⟩ => regrow_solution.mpr (measurement_datum h),fun h => ?_⟩
  obtain ⟨_,_,_,r⟩ := factors_live.mp h
  exact ⟨_,r.quadrance⟩

#print axioms FactorsState
#print axioms factors_full
#print axioms factors_datum
#print axioms factors_live
#print axioms factors_second
#print axioms factors_measure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
