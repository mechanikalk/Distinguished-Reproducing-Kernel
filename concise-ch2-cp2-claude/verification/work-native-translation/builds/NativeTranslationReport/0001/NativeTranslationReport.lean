import NativeTranslationState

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


structure TranslationReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : CellReport Q e f i
  geometry : ∀ o, MarkedMove Q e f o → ∀ x y, (∃ q t, ReadGram Q e f o (NearForm Q e f o) x y q t ∧ ShiftAdd Q e f o t q e ∧
      ∀ u v, ReadGram Q e f o (NearForm Q e f o) x y u v → u=q ∧ v=t) ∧
    ((∃ q t, ReadGram Q e f o (FarForm Q e f o) x y q t) ↔ FreePair Q x y)
  arithmetic : ∀ a k o A, MotionTest Q a k o → MotionGraph Q a k o A →
    ReadArithmetic Q a k o A
  generated : ∀ a k o, MotionTest Q a k o ↔ MotionState Q a k o (Recorded Q a k)
  cells : ∀ a k o, LocalTest Q a k o ↔ TranslationState Q a k o (Recorded Q a k)
  sectionTest : ∀ a k o, GeneratedTest Q a k o ↔ TranslationState Q a k o (Recorded Q a k)
  repeated : HasMotion Q ↔ ∀ P, ColumnSteps Q P → Equivalent Q P ∧ HasMotion P ∧
    ∀ a k o K, ExtendsCells Q a k o K → MotionState P a k o K
  table : ∀ (K : X → X → X → Prop) a k o, TableTest K a k o ↔ MotionState (KernelEdges K) a k o K
  datum : ∀ (K : X → X → X → Prop) a k o, TableTest K a k o ↔ Datum K a k o
  fixed : ∀ A : X → X → X → Prop, Regenerates A ↔ ∃ a k o K,
    MotionState (Flow.Contact A) a k o K ∧ MotionGraph (Flow.Contact A) a k o A
  boundary : MotionCore collapsed true true false ∧ (∃ T, Reversible collapsed T) ∧
    (∃ x y, collapsed x y) ∧ ¬ Gap collapsed true false ∧
    (¬ ∃ M, Slide collapsed true M ∧ M false true) ∧
    Recognize collapsed true ∧ UnitColumn collapsed true true
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) →
    MotionState (KernelEdges K) e f o K

theorem translation_report (h : Three Q e f i) : TranslationReport Q e f i := by
  have r := cell_report h
  refine ⟨r,fun _ => motion_values,fun _ _ _ _ => redraw_arithmetic,
    fun _ _ _ => motion_bootstrap,fun _ _ _ => local_return,fun _ _ _ => section_bootstrap,
    motion_repeat,fun _ _ _ _ => motion_table,fun _ _ _ _ => table_datum,
    fun _ => motion_fixed,collapsed_example,?_⟩
  intro s K o ho k
  exact motion_state.mpr (translation_state.mpr (r.recover s K o ho k))

#print axioms TranslationReport
#print axioms translation_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
