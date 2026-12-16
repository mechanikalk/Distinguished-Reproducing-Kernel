import NativeContactOne

/-! Recover the missing-label condition from the full solution and classify every possible presentation of either graph. -/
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

theorem supplied_missing (h : Start Q e f o) (v : RowGraph Q e f o A) : SingleMissing A := by
  have g := factor_geometry h
  have p := h.1.spine
  have b := (motion_channel (motion_test.mpr h).marked).mp ((row_graph g.sample).mp v)
  exact (missing_exact g v).mpr
    (Polar.identify p h.from_contact ((commute_abelian p).mp h.2.1) b).1.reverse

theorem live_missing (l : LiveReading A) (m : MeasureReturn A) : SingleMissing A := by
  obtain ⟨_,_,_,t,v⟩ := m.decode l
  exact supplied_missing t.2.start v

structure OneState (K : X → X → X → Prop) (e f o : X) : Prop where
  prior : FactorsState K e f o
  missing : ∀ A, Measures A K → SingleMissing A
  read : ∀ A, Measures A K → OneArithmetic A (Touches K o) e f o
  agreement : ∀ A, Measures A K → ∀ (P : X → X → Prop) b i j,
    FactorGeometry P b i j → RowGraph P b i j A → Equivalent (Touches K o) P ∧ e=b ∧ o=j

theorem one_state : OneState K e f o ↔ FactorsState K e f o := by
  refine ⟨fun d => d.prior,fun h => ?_⟩
  have g := h.admitted.2
  exact ⟨h,fun _ a => live_missing a.1 a.2.1,
    fun _ a => (one_decoder g ((h.exactly _).mp a)).mp (live_missing a.1 a.2.1),
    fun _ a _ _ _ _ => one_unique g ((h.exactly _).mp a) (live_missing a.1 a.2.1)⟩

theorem one_datum : OneState K e f o ↔ Datum K e f o := one_state.trans factors_datum

theorem one_live : LiveReading K ∧ Agree K (Regrow K) ↔ ∃ e f o, OneState K e f o :=
  factors_live.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => one_state.symm)

theorem one_solution (h : LiveReading A) (m : MeasureReturn A) :
    ∃ e f o, OneState (MeasureRead A LiftTable) e f o ∧
      OneArithmetic A (Flow.Contact A) e f o := by
  obtain ⟨_,_,_,t,v⟩ := m.decode h
  have d := measured_model t v
  exact ⟨_,_,_,one_datum.mpr (self_consistent.mp (d.under d.both.1)),
    (one_decoder (factor_geometry t.2.start) v).mp (live_missing h m)⟩

#print axioms supplied_missing
#print axioms live_missing
#print axioms OneState
#print axioms one_state
#print axioms one_datum
#print axioms one_live
#print axioms one_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
