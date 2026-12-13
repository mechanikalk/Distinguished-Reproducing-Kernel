import NativeTransposeState

/-! The solution carries its incidence reconstruction and arithmetic laws. Each implication keeps its hypotheses. -/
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
open OrbitPlane.Polar.Reproduction.Paired
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State



structure TransposeReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : TranslationReport Q e f i
  marked : ∀ (K : X → X → X → Prop) a b o, SymmetryTest K a b o ↔ Datum K a b o
  completion : ∀ (K : X → X → X → Prop) a b o, StripTest K a b o →
    TransposeState (MovementCell (KernelEdges K) a b o) a b o ∧
    OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Finishes K (MovementCell (KernelEdges K) a b o) ∧
    ∀ L, OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Finishes K L → Agree (MovementCell (KernelEdges K) a b o) L
  contact : ∀ (K : X → X → X → Prop) a b o, MarkedCells K a b o → TransposeState (MovementCell (Touches K o) a b o) a b o
  maximal : ∀ K : X → X → X → Prop, MaxStrip K ↔ HasTranspose K
  live : ∀ K : X → X → X → Prop, LiveReading K ∧ Agree K (Rebuilt K) ↔
    ∃ a b o, TransposeState K a b o
  readings : ∀ A : X → X → X → Prop, LiveReading A ∧ CellReturn A ↔
    ∃ a b o, Decoded (Flow.Contact A) a b o (FromCells A MovementCell) A
  unique : ∀ K A : X → X → X → Prop, Projects K A →
    ∀ L, Projects L A → Agree L (Rebuilt L) → Agree (Rebuilt K) L
  stable : ∀ K : X → X → X → Prop, Agree (Rebuilt K) (Rebuilt (Rebuilt K)) ∧
    (∀ op, Agree (FoldCells K op) (FoldCells (Rebuilt K) op)) ∧
    ∀ x y, FoldInverse K x y ↔ FoldInverse (Rebuilt K) x y
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) →
    TransposeState K e f o

theorem transpose_report (h : Three Q e f i) : TransposeReport Q e f i := by
  have r := translation_report h
  exact ⟨r,fun _ _ _ _ => symmetry_datum,fun _ _ _ _ t => ⟨t.recovery,t.finish,fun _ => t.unique⟩,
    fun _ _ _ _ => MarkedCells.recovery,fun _ => strip_maximal,fun _ => transpose_live,
    fun _ => live_bootstrap,fun _ _ t => (unique_measurement t).2.2,
    fun K => ⟨idempotent_rebuild K,repeat_ops K⟩,
    fun s K o p k => transpose_full.mpr (r.recover s K o p k)⟩

#print axioms TransposeReport
#print axioms transpose_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
