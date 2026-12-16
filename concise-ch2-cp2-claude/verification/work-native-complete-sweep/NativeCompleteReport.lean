import NativeCompleteRenew

/-! The return selects a particular successor within the admissible family. The support criterion retains the phase, contact, coverage and convergence conditions. -/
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

theorem orbit_plane : MeasuredPlane Q e f o ↔ ∃ K, SurveyInput Q K e f o :=
  ⟨fun g => ⟨_,(renew_output (measured_iff.mp g)).1⟩,
    fun ⟨_,g⟩ => measured_iff.mpr g.near.tests⟩

theorem orbit_support : Three Q e f i ∧ Sweep Q e ↔
    (∃ o K, SurveyInput Q K e f o) ∧ PhaseImage Q e i ∧
      OrbitPlane.Contact Q e f ∧ Continuity.Cover Q e ∧ Settled Q e :=
  spread_support.trans (and_congr (exists_congr fun _ => orbit_plane) Iff.rfl)

structure OrbitReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : SpreadReport Q e f i
  recover : Sweep Q e → ∃ o, PhaseImage Q e i ∧ MeasuredSolution Q e f o ∧
    SurveyInput Q (Renew Q e f o) e f o ∧ OrbitReturn Q (Renew Q e f o) e f o
  index : ∀ (P : X → X → Prop) K a b o, SurveyInput P K a b o ↔ DualTests P a b o ∧
    ∃ j, SuccessorPoint P a j ∧ Agree K (AtIndex P a b o j)
  unique : ∀ (P : X → X → Prop) K a b o, SurveyInput P K a b o →
    ∃ j, SuccessorPoint P a j ∧ Agree K (AtIndex P a b o j) ∧
      ∀ k, SuccessorPoint P a k → Agree K (AtIndex P a b o k) → k=j
  degree : ∀ (P : X → X → Prop) K a b o h j, SurveyInput P K a b o → Plus P a b a a h →
    SuccessorPoint P a j → Agree K (AtIndex P a b o j) →
      (OrbitReturn P K a b o ↔ Plus P a b h a j)
  renew : ∀ (P : X → X → Prop) a b o, DualTests P a b o →
    SurveyInput P (Renew P a b o) a b o ∧ OrbitReturn P (Renew P a b o) a b o
  fixed : ∀ (K : X → X → X → Prop) a b o, Datum K a b o ↔
    SurveyInput (KernelEdges K) K a b o ∧ Agree K (Reapply K a b o)
  complete : ∀ (K : X → X → X → Prop) a b o, CompleteTest K a b o ↔ Datum K a b o
  incidence : ∀ (P R : X → X → Prop) K a b o u v w, SurveyInput P K a b o →
    SurveyInput R K u v w → Equivalent P R

theorem orbit_report (h : Three Q e f i) : OrbitReport Q e f i := by
  have r := spread_report h
  refine ⟨r,?_,fun _ _ _ _ _ => survey_index,fun _ _ _ _ _ => SurveyInput.unique_index,
    fun _ _ _ _ _ _ _ => degree_selection,fun _ _ _ _ => renew_output,
    fun _ _ _ _ => reapply_iff,fun _ _ _ _ => complete_test_iff,
    fun _ _ _ _ _ _ _ _ _ => survey_unique⟩
  intro s
  obtain ⟨o,g,k,m⟩ := r.recover s
  exact ⟨o,k,m,renew_output (measured_iff.mp g)⟩

#print axioms orbit_plane
#print axioms orbit_support
#print axioms OrbitReport
#print axioms orbit_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
