import NativeCompleteRenew

/-! A single application yields the same kernel on all admissible tables over the same incidence with the same unit. The original degree is immaterial for this construction. -/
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

theorem renew_exact (d : DualTests Q e f o) :
    Reconstructs Q e f o (Renew Q e f o) :=
  direct_dual.mpr ⟨dual_tests_start.mp d,(renew_output d).1.near.labels (renew_output d).2⟩

theorem renew_unique (d : DualTests Q e f o) (w : Datum K e i j)
    (t : Equivalent Q (KernelEdges K)) : o=j ∧ Agree K (Renew Q e f o) := by
  obtain ⟨v,k⟩ := tests_unique d w t
  exact ⟨v,fun x y z => (k x y z).trans ((renew_exact d).both.2.1 x y z).symm⟩

theorem reapply_renew (g : SurveyInput Q K e f o) :
    Agree (Reapply K e f o) (Renew Q e f o) := by
  have d := g.near.tests
  have u := move_tests d g.near.edges
  have v := (renew_exact u).both.1
  exact (renew_unique d (renew_datum u)
    (fun x y => (g.near.edges x y).trans (v x y))).2

theorem reapply_once (g : SurveyInput Q K e f o) :
    let T := Reapply K e f o
    Equivalent (KernelEdges K) (KernelEdges T) ∧ Datum T e f o ∧
    Agree T (Reapply T e f o) ∧ (Agree K T ↔ OrbitReturn Q K e f o) := by
  have d := move_tests g.near.tests g.near.edges
  have v := reapply_renew g
  refine ⟨(renew_exact d).both.1,renew_datum d,(reapply_iff.mp (renew_datum d)).2,?_⟩
  exact Iff.trans ⟨fun h x y z => (h x y z).trans (v x y z),
    fun h x y z => (h x y z).trans (v x y z).symm⟩ (renew_fixed g)

theorem reapply_same (g : SurveyInput Q K e f o) (v : SurveyInput P L e i j)
    (t : Equivalent (KernelEdges K) (KernelEdges L)) :
    o=j ∧ Agree (Reapply K e f o) (Reapply L e i j) := by
  have d := move_tests g.near.tests g.near.edges
  have b := reapply_once v
  have result := renew_unique d b.2.1 (fun x y => (t x y).trans (b.1 x y))
  exact ⟨result.1,fun _ _ _ => (result.2 _ _ _).symm⟩

theorem survey_exists :
    (∃ K, SurveyInput Q K e f o) ↔ (∃ K, Datum K e f o ∧ Equivalent Q (KernelEdges K)) :=
  Iff.trans ⟨fun ⟨_,g⟩ => g.near.tests,fun d => ⟨_,(renew_output d).1⟩⟩ tests_exist

theorem every_index_reapplies (d : DualTests Q e f o) (mj : SuccessorPoint Q e j)
    (two : Plus Q e f e e h) :
    let T := AtIndex Q e f o j
    Agree (Reapply T e f o) (Renew Q e f o) ∧
      (Agree T (Reapply T e f o) ↔ Plus Q e f h e j) := by
  have g := at_index d mj
  exact ⟨reapply_renew g, (reapply_once g).2.2.2.trans
    (degree_selection g two mj (fun _ _ _ => Iff.rfl))⟩

#print axioms renew_exact
#print axioms renew_unique
#print axioms reapply_renew
#print axioms reapply_once
#print axioms reapply_same
#print axioms survey_exists
#print axioms every_index_reapplies
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
