import NativeBasisTable

/-! Only implications for independently established additional tests
are attached to the earlier solution. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Basis
open Projective (quadrance spread)

structure BasisReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : FlowReport Q e f i
  initial : Intrinsic Q e f i
  analytic : Basis.Full Q e f i ↔ Flow.Ready Q e f i
  emitting : Emits Q e i → Basis.Full Q e f i
  finite : Basic Q e f i
  separation : Separated Q e
  square : ∃ j, Opposite Q e f e j ∧ Times Q e f i i j
  coverage : ∀ x, Visits Q e i x ↔ PointReached Q e f i x
  column : Centered Q e ↔ TripleDefinite Q e f ∧ NormSum Q e f
  reach : Centered Q e ↔ ReachedStep Q e f i
  tests : ∀ o, Origin Q o → ∀ A, Flow.Channel Q e A →
    (Centered Q e ↔ Everywhere Q e o A) ∧ (Column Q e o A ↔ Bootstrap Q e f) ∧
    (Centered Q e ↔ Measured Q e f i o A)
  geometry : Centered Q e → Bootstrap Q e f
  feedback : ∀ o A, Measured Q e f i o A →
    Sparse A e f i o ∧ Measured (Flow.Contact A) e f i o A ∧
    Flow.Arithmetic Q e A ∧ (∀ b, CenteredTable (Flow.Signed A b))
  stronger : Flow.TableLimits Q e f i → Centered Q e

theorem basis_report (h : Three Q e f i) : BasisReport Q e f i := by
  have c := intrinsic_iff.mpr h
  have p := c.basic.panel
  refine ⟨flow_report h,c,full_iff,c.full,c.basic,c.turning.separated c.limits,c.basic.square,
    visits_iff c.basic,centered_iff p,centered_reached h,?_,Basis.bootstrap c.geometry,?_,?_⟩
  · intro o ho A a
    exact ⟨both_readings p ho a,from_column c.geometry ho a,
      fun k => measured_iff.mpr ⟨h,(centered_reached h).mp k,ho,a⟩,
      fun m => (centered_reached h).mpr m.reached⟩
  · intro o A m
    have d := (Flow.channel_recovery h m.reached m.channel).1
    exact ⟨m.sparse,m.feedback,Flow.arithmetic d.contact d.unit,fun b =>
      signed_of_reading m b (fun _ _ _ => Iff.rfl)⟩
  · intro t
    exact (centered_reached h).mpr (Flow.Ready.reached ⟨initial_rows.mpr h,t⟩)

#print axioms basis_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
