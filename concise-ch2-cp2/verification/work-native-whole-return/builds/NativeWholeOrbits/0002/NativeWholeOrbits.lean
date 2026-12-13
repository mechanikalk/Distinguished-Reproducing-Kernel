import NativeWholeSymmetry
import NativeWholeRepeat

/-! All positive powers have exactly the same full-label transports. The returned value distinguishes them. -/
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

theorem SurveyInput.readings (g : SurveyInput Q K e f o) :
    CompleteRead Q (Transport K) A e o t u ↔ FullWalk Q (LabelOrbit K e) A o t u :=
  (complete_read_congr g.symmetries).trans
    ((probe_walk g.near.spine g.near.anchor g.near.abelian).trans 
      ⟨fun w => w.restrict (fun x => (g.orbit x).mpr),
       fun w => w.restrict (fun x => (g.orbit x).mp)⟩)

theorem SurveyInput.diagonal_return (g : SurveyInput Q K e f o) :
    (∃ x t u, LabelOrbit K e x ∧ K x x t ∧
      CompleteRead Q (Transport K) (BackProjection Q e f o) e o t u ∧ ConstantRow K o u) ↔
    OrbitReturn Q K e f o :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr g.readings Iff.rfl))

theorem recompute_congr (v : ∀ D, G D ↔ F D) :
    Agree (Recompute Q G e f o) (Recompute Q F e f o) := by
  have ret (t : X) : ReturnTo Q G e f o t ↔ ReturnTo Q F e f o t :=
    exists_congr fun _ => and_congr (complete_read_congr v) Iff.rfl
  intro x y z
  constructor
  · rintro ⟨h,t,b,tick,ok,entry,path⟩
    exact ⟨h,t,b,tick,fun j u s k => (ret u).mp (ok j u s k),entry,path⟩
  rintro ⟨h,t,b,tick,ok,entry,path⟩
  exact ⟨h,t,b,tick,fun j u s k => (ret u).mpr (ok j u s k),entry,path⟩

theorem SurveyInput.recompute (g : SurveyInput Q K e f o) :
    Agree (Recompute Q (Transport K) e f o) (Renew Q e f o) :=
  fun x y z => (recompute_congr g.symmetries x y z).trans (recompute_renew g.near.tests x y z)

theorem relative_selection (g : DualTests Q e f o) (mj : SuccessorPoint Q e j)
    (mk : SuccessorPoint Q e k) (two : Plus Q e f e e h) :
    let T := AtIndex Q e f o j
    let U := AtIndex Q e f o k
    (∀ D, Transport T D ↔ Transport U D) ∧
    (Agree T U ↔ j=k) ∧
    (Agree T (Recompute Q (Transport U) e f o) ↔ Plus Q e f h e j) := by
  have v := at_index g mj
  have w := at_index g mk
  have eq := w.recompute
  have b := v.near
  refine ⟨index_symmetries g mj mk,⟨degree_unique b.spine b.anchor b.abelian mj mk,?_⟩,
    (Iff.intro (fun a x y z => (a x y z).trans (eq x y z))
      (fun a x y z => (a x y z).trans (eq x y z).symm)).trans
      ((renew_fixed v).trans (degree_selection v two mj (fun _ _ _ => Iff.rfl)))⟩
  rintro rfl
  exact fun _ _ _ => Iff.rfl

#print axioms SurveyInput.readings
#print axioms SurveyInput.diagonal_return
#print axioms recompute_congr
#print axioms SurveyInput.recompute
#print axioms relative_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
