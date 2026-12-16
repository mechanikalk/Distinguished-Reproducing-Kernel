import NativeWholeRepeat
import NativeWholeColumnBase

/-! Testing the whole column and testing its single slide-selected contact characterize the same geometric inputs. A shared edge witnesses occupancy directly. -/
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


theorem column_closure_iff : ColumnClosure Q e f o ↔ DualTests Q e f o := by
  refine ⟨ColumnClosure.tests,?_⟩
  intro g
  have p := g.1.geometry.spine
  have v := recompute_renew g
  have row := (renew_output g).1.near.unit_row
  exact ⟨⟨p.origin,fun _ _ => p.reverse,two_sections p,p.exchange,p.orbits⟩,
    ⟨o,e,e,(v o e e).mpr (row e)⟩,fun x k =>
      ((renew_exact g).both.1 x e).mpr ((v.edges x e).mp k)⟩

theorem one_closure_iff : OneClosure Q e f o ↔ DualTests Q e f o :=
  ⟨OneClosure.tests,fun g => (column_closure_iff.mpr g).one⟩

theorem single_contact_iff :
    (IncidenceSite Q e f o ∧ ∃ M x, Slide Q f M ∧ M o e ∧ M x o ∧
      KernelEdges (Recompute Q (ProbeSymmetry Q) e f o) x e ∧ Q x e) ↔ DualTests Q e f o := by
  apply Iff.trans _ one_closure_iff
  constructor
  · rintro ⟨s,M,x,m,me,mx,⟨_,_,k,_⟩,hit⟩
    exact ⟨s,⟨_,_,_,k⟩,M,x,m,me,mx,fun _ => hit⟩
  intro g
  obtain ⟨M,x,m,me,mx,close⟩ := g.2.2
  have hit := slide_computed g.spine g.2.1 m me mx
  exact ⟨g.1,M,x,m,me,mx,hit,close hit⟩

#print axioms column_closure_iff
#print axioms one_closure_iff
#print axioms single_contact_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
