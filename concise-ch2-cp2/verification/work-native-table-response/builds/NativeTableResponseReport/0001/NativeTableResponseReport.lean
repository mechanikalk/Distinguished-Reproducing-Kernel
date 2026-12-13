import NativeTableResponseOneReading

/-! The report recovers the motion laws and exact reproduction at every supported level. All geometric tests are implications and retain their input conditions. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}


open Generation Continuity AreaLaw OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction

structure TableResponseReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : PolarTransportReport Q e f i
  tests : ∀ K o, FreeData K e f o ↔ Datum K e f o
  quadrance : ∀ K o, Datum K e f o ↔ MotionData K e f o ∧ Agree K (FromQuadrance K)
  spread : ∀ K o, Datum K e f o ↔ MotionData K e f o ∧ Agree K (FromSpread K)
  normalized : ∀ K o, MotionData K e f o → Normalized (KernelEdges K) e f o
  arithmetic : ∀ K o, MotionData K e f o → ∀ A, Reading K A →
    Flow.Arithmetic (KernelEdges K) e A ∧ AreaArithmetic (KernelEdges K) e f A ∧
    (∀ x y q t, Flow.Rebuild A x y q t ↔ GramAreas (KernelEdges K) e f true x y q t) ∧
    Agree (Remeasure A) (Dual (KernelEdges K) e true)
  unique : ∀ K o, MotionData K e f o → ∀ A, Reading K A →
    let J := Remeasure A
    MotionData J e f o ∧ Reading J A ∧ Agree J (FromQuadrance J) ∧ Agree J (FromSpread J) ∧
      ∀ L g j k, MotionData L g j k → Reading L A →
        (Agree L (FromQuadrance L) ∨ Agree L (FromSpread L)) → e=g ∧ o=k ∧ Agree J L
  pair : ∀ K o, MotionData K e f o → ∀ A, Reading K A →
    ∃ L, Polar.Closure (Remeasure A) L e f o ∧
      ∀ B, Polar.Closure (Remeasure A) B e f o → Agree B L
  alternative : ∀ K o, PencilData K e f o →
    ∃ J, SameObservations K J ∧ Candidate J e f o ∧ ¬ Agree K J ∧
      Agree (FromQuadrance J) K ∧ Agree (FromSpread J) K ∧
      ¬ Agree J (FromQuadrance J) ∧ ¬ Agree J (FromSpread J)
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) → FreeData K e f o

theorem tableResponse_report (h : Three Q e f i) : TableResponseReport Q e f i := by
  have r := polarTransport_report h
  refine ⟨r,fun _ _ => free_iff.trans pencil_data_iff,fun _ _ => quadrance_iff,
    fun _ _ => spread_iff,fun _ _ => MotionData.normalized,fun _ _ m _ => m.decode,
    fun _ _ m _ => m.unique,fun _ _ m _ => m.pair,fun _ _ => PencilData.unfixed,?_⟩
  intro s K o ho k
  have m := r.closure s K (Dual Q e false) o ho k (fun _ _ _ => Iff.rfl)
  exact free_iff.mpr (pencil_data_iff.mpr (closure_iff.mp m).1)

#print axioms TableResponseReport
#print axioms tableResponse_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
