import NativeTranslationWitness

/-! The unit column generates its translations and the two local tests return on every decoded table. -/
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

def TranslationRecovery (Q : X → X → Prop) (e f o : X) (K A : X → X → X → Prop) :=
  CellRecovery Q e f o K A ∧ TableTest (FromColumn A) e f o ∧
    ∀ P, ColumnSteps (Flow.Contact A) P →
      LocalTest P e f o ∧ LocalWitness P e f o ∧ SumLaws P o ∧ GeneratedTest P e f o ∧
        CellState P e f o K

theorem translation_recovery (h : ExtendsCells Q e f o K) (v : OneColumn Q e f A) :
    TranslationRecovery Q e f o K A := by
  have c := cell_recovery h v
  refine ⟨c,table_test.mpr (tests_iff.mpr (cells_iff.mpr (both_tables.mp c.2.1).1)),?_⟩
  intro P m
  have a := c.2.2.2 P m
  have l := local_test.mpr a.replays.start
  exact ⟨l,l.witness,l.laws,local_generated.mp l,cell_state.mpr a⟩

structure TranslationState (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) : Prop where
  localTest : LocalTest Q e f o
  generated : GeneratedTest Q e f o
  witness : LocalWitness Q e f o
  table : TableTest K e f o
  sum : SumLaws Q o
  recovered : CellState Q e f o K
  quadrance : TranslationRecovery Q e f o K (ColumnQ Q e f)
  spread : TranslationRecovery Q e f o K (ColumnT Q e f)
  either : ∀ A, OneColumn Q e f A → TranslationRecovery Q e f o K A

theorem translation_state : TranslationState Q e f o K ↔ CellState Q e f o K := by
  refine ⟨fun h => h.recovered,fun h => ?_⟩
  have l := local_test.mpr h.extendsCells.replays.start
  exact ⟨l,local_generated.mp l,l.witness,table_test.mpr h.self,l.laws,h,
    translation_recovery h.extendsCells (.inl fun _ _ _ => Iff.rfl),
    translation_recovery h.extendsCells (.inr fun _ _ _ => Iff.rfl),
    fun _ => translation_recovery h.extendsCells⟩

theorem table_bootstrap : TableTest K e f o ↔ TranslationState (KernelEdges K) e f o K :=
  table_test.trans (cell_bootstrap.trans translation_state.symm)

theorem section_bootstrap : GeneratedTest Q e f o ↔ TranslationState Q e f o (Recorded Q e f) :=
  generated_test.trans (cell_from_origin.trans translation_state.symm)

theorem local_return : LocalTest Q e f o ↔ TranslationState Q e f o (Recorded Q e f) :=
  local_generated.trans section_bootstrap

theorem translation_repeat : HasSection Q ↔ ∀ P, ColumnSteps Q P → Equivalent Q P ∧ HasSection P ∧
    ∀ e f o K, ExtendsCells Q e f o K → TranslationState P e f o K := by
  refine has_section.trans (cell_repeat.trans ?_)
  exact forall_congr' fun _ => imp_congr Iff.rfl (and_congr Iff.rfl
    (and_congr has_section.symm (forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => imp_congr Iff.rfl translation_state.symm)))

theorem table_unique (h : TableTest K e f o) (l : TableTest L e i j)
    (g : Equivalent (KernelEdges K) (KernelEdges L)) : o=j ∧ Agree K L :=
  (table_test.mp h).unique (table_test.mp l) g

#print axioms TranslationRecovery
#print axioms translation_recovery
#print axioms TranslationState
#print axioms translation_state
#print axioms table_bootstrap
#print axioms section_bootstrap
#print axioms local_return
#print axioms translation_repeat
#print axioms table_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
