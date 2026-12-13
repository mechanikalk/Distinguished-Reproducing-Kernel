import NativeShearIteration

/-! Local laws and their persistence under incidence recovery from either sign or either compact measurement. -/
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

structure ShearLaws (Q : X → X → Prop) : Prop where
  realized : ∃ e f o, ColumnState Q e f o (Recorded Q e f)
  check : ∀ e f o, Replays Q e f o ↔ Start Q e f o
  forced : ∀ e f o K, Reconstructs Q e f o K ↔ Start Q e f o ∧ Agree K (Recorded Q e f)
  decode : ∀ e f o K A, Reconstructs Q e f o K → OneColumn Q e f A → ColumnRecovery Q e f o K A
  unique : ∀ e f o i j K L, Reconstructs Q e f o K → Reconstructs Q e i j L →
    o=j ∧ Agree K L ∧ Agree (ReverseValue Q e K) (ReverseValue Q e L)
  bootstrap : ∀ e f o, Replays Q e f o ↔ ColumnState Q e f o (Recorded Q e f)

theorem shear_laws : ShearLaws Q ↔ AdmitsPair Q :=
  ⟨fun h => unmarked_columns.mpr h.realized,fun h =>
    ⟨unmarked_columns.mp h,fun _ _ _ => replays_iff,fun _ _ _ _ => reconstructs_recorded,
     fun _ _ _ _ _ => column_recovery,fun _ _ _ _ _ _ _ => Reconstructs.unique,
     fun _ _ _ => local_bootstrap⟩⟩

theorem shear_repeat : AdmitsPair Q ↔ ∀ P, ColumnSteps Q P → Equivalent Q P ∧ ShearLaws P ∧
    ∀ e f o K, Reconstructs Q e f o K → ColumnState P e f o K := by
  constructor
  · rintro ⟨e,f,o,K,h⟩ P m
    have g := steps_edges m
    exact ⟨g,shear_laws.mpr ⟨_,_,_,_,h.under g⟩,fun _ _ _ _ k => (restart_columns k m).1⟩
  exact fun h => shear_laws.mp (h Q (fun _ a _ => a)).2.1

theorem shear_state : ColumnState Q e f o K ↔ RealizesTable Q e f o K :=
  column_state.trans reconstructs_iff

theorem shear_build (h : Start Q e f o) : ColumnState Q e f o (Build Q e f o) :=
  shear_state.mpr (start_iff.mp h).realizes

#print axioms ShearLaws
#print axioms shear_laws
#print axioms shear_repeat
#print axioms shear_state
#print axioms shear_build
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
