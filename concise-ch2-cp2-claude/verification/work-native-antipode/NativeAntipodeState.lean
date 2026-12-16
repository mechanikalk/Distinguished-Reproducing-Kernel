import NativeAntipodeReturn
import NativeAntipodeCriterion

/-! For the full datum the symmetry criterion holds as well. The direct reconstruction and return of either graph were proved before imposing this extra restriction. -/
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

structure AntipodeState (K : X → X → X → Prop) (e f o : X) : Prop where
  prior : OneState K e f o
  read : ∀ A, Measures A K → AntipodeArithmetic A (Touches K o) e f o
  symmetry : ∀ A, Measures A K → SymmetricLabels A
  central : ∀ A, Measures A K → NormsCentral (Touches K o) e f
  feedback : ∀ A, Measures A K → Agree (TableReturn A) A
  repeatable : ∀ A, Measures A K → ∀ B, Agree B (TableQuadrance A) ∨ Agree B (TableSpread A) →
    AntipodeArithmetic B (Touches K o) e f o ∧ Agree (TableReturn B) B ∧
    Agree (TableQuadrance B) (TableQuadrance A) ∧ Agree (TableSpread B) (TableSpread A)

theorem antipode_state : AntipodeState K e f o ↔ OneState K e f o := by
  refine ⟨fun d => d.prior,fun h => ?_⟩
  have g := h.prior.admitted.2
  have v := fun A => (h.prior.exactly A).mp
  exact ⟨h,fun _ a => antipode_decoder g (v _ a),
    fun _ a => (missing_symmetric g (v _ a)).mp (h.missing _ a),
    fun _ a => (missing_central g (v _ a)).mp (h.missing _ a),
    fun _ a => projection_return g (v _ a),fun _ a => projection_fold g (v _ a)⟩

theorem antipode_datum : AntipodeState K e f o ↔ Datum K e f o := antipode_state.trans one_datum

theorem antipode_live : LiveReading K ∧ Agree K (Regrow K) ↔ ∃ e f o, AntipodeState K e f o :=
  one_live.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => antipode_state.symm)

theorem antipode_solution (h : LiveReading A) (m : MeasureReturn A) :
    ∃ e f o, AntipodeState (MeasureRead A LiftTable) e f o ∧
      AntipodeArithmetic A (Flow.Contact A) e f o ∧ Agree (TableReturn A) A := by
  obtain ⟨_,_,_,t,v⟩ := m.decode h
  have d := measured_model t v
  have g := factor_geometry t.2.start
  exact ⟨_,_,_,antipode_datum.mpr (self_consistent.mp (d.under d.both.1)),
    antipode_decoder g v,projection_return g v⟩

#print axioms AntipodeState
#print axioms antipode_state
#print axioms antipode_datum
#print axioms antipode_live
#print axioms antipode_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
