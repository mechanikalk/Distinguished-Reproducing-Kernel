import NativeWholeFeedback
import NativeWholeOrbits

/-! The two readings agree throughout the candidate family. A repeat of the whole table depends on the exponent only through its test for equality. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem SurveyInput.surveyed (g : SurveyInput Q K e f o) :
    Surveyed Q K A e o t u ↔ CompleteRead Q (Transport K) A e o t u := by
  have p := g.near.spine
  have k := g.near.2.2.1
  refine Iff.trans ?_ ((complete_read_congr g.symmetries).trans
    (probe_walk p g.near.anchor g.near.abelian)).symm
  refine Iff.trans ?_ (full_walk_iff p (fun _ n => normal_live p n)).symm
  refine ⟨surveyed_pair p g.near.anchor g.near.edges k,?_⟩
  rintro ⟨_,_,_,nx,ny,r,s,v⟩
  exact survey_pair p k (normal_live p nx) (normal_live p ny)
    ((g.orbit _).mpr nx) ((g.orbit _).mpr ny) r s v

theorem SurveyInput.observations (g : SurveyInput Q K e f o) :
    Surveyed Q K A e o t u ↔
      ∃ D x y v, Transport K D ∧ D e x ∧ D f y ∧ A o x t v ∧ A x y v u :=
  g.surveyed.trans (g.readings.trans (orbit_walk g t u))

theorem SurveyInput.residual (g : SurveyInput Q K e f o) :
    Agree (Feedback K e f o) (Recompute Q (Transport K) e f o) :=
  fun x y z => (g.feedback x y z).trans (g.recompute x y z).symm

theorem feedback_once (g : SurveyInput Q K e f o) :
    let T := Feedback K e f o
    Equivalent Q (KernelEdges T) ∧ Reproduces T e f o ∧
    (∀ D, Transport K D ↔ Transport T D) ∧
    (Agree K T ↔ OrbitReturn Q K e f o) := by
  have v := g.feedback
  have r := survey_change (renew_output g.near.tests).1 (fun x y z => (v x y z).symm)
  exact ⟨r.near.edges,reproduces_iff.mpr (r.near.datum ((renew_fixed r).mp v)),
    candidate_label_group g r,
    (Iff.intro (fun h x y z => (h x y z).trans (v x y z))
      (fun h x y z => (h x y z).trans (v x y z).symm)).trans (renew_fixed g)⟩

theorem feedback_selection (g : DualTests Q e f o) (mj : SuccessorPoint Q e j)
    (mk : SuccessorPoint Q e k) (two : Plus Q e f e e h) :
    let T := AtIndex Q e f o j
    let U := AtIndex Q e f o k
    let V := Feedback T e f o
    Reproduces V e f o ∧ Equivalent Q (KernelEdges V) ∧
    (∀ D, Transport T D ↔ Transport U D) ∧ (∀ D, Transport T D ↔ Transport V D) ∧
    (Agree T U ↔ j=k) ∧ Agree V (Feedback U e f o) ∧
    (Agree T V ↔ Plus Q e f h e j) := by
  obtain ⟨act,only,_⟩ := relative_selection g mj mk two
  have v := at_index g mj
  obtain ⟨b,fix,k,equiv⟩ := feedback_once v
  exact ⟨fix,b,act,k,only,
    fun x y z => (v.feedback x y z).trans ((at_index g mk).feedback x y z).symm,
    equiv.trans (degree_selection v two mj (fun _ _ _ => Iff.rfl))⟩

#print axioms SurveyInput.surveyed
#print axioms SurveyInput.observations
#print axioms SurveyInput.residual
#print axioms feedback_once
#print axioms feedback_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
