import NativeCompleteLevels
import NativeCompleteStable

/-! Identify both signed tables from the exhausting walk. Phase, contact, coverage and settling remain explicit in the closure criterion. -/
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

variable {M N D : X → X → Prop}

theorem renew_agrees (d : DualTests Q e f o) :
    Agree (Renew Q e f o) (SpreadKernel Q e f o) ∧
    Agree (ReverseValue Q e (Renew Q e f o)) (SpreadPartner Q e f o) := by
  have k := (renew_exact d).both
  have v := (spread_reconstruct (measured_iff.mpr d)).both
  exact ⟨fun x y z => (k.2.1 x y z).trans (v.2.1 x y z).symm,
    fun x y z => (k.2.2 x y z).trans (v.2.2 x y z).symm⟩

theorem renew_partners (d : DualTests Q e f o) :
    Partners (Renew Q e f o) (ReverseValue Q e (Renew Q e f o)) e f o := by
  have g := d.1.geometry
  have v := (renew_exact d).both
  exact regenerate g.spine g.anchor ((dilation_abelian g.spine g.anchor).mp d.2) v.2.1 v.2.2

theorem orbit_closed : ClosedDrawing K ↔
    ∃ e f o i, let Q := TableEdges K
      let T := Renew Q e f o
      (∃ L, SurveyInput Q L e f o) ∧ PhaseImage Q e i ∧ OrbitPlane.Contact Q e f ∧
      Continuity.Cover Q e ∧ Settled Q e ∧ (Agree K T ∨ Agree K (ReverseValue Q e T)) := by
  apply spread_closed.trans
  constructor
  · rintro ⟨e,f,o,i,g,phase,u,v,w,h⟩
    have k := renew_agrees (measured_iff.mp g)
    exact ⟨e,f,o,i,orbit_plane.mp g,phase,u,v,w,h.imp
      (fun a x y z => (a x y z).trans (k.1 x y z).symm)
      (fun a x y z => (a x y z).trans (k.2 x y z).symm)⟩
  rintro ⟨e,f,o,i,⟨_,g⟩,phase,u,v,w,h⟩
  have k := renew_agrees g.near.tests
  exact ⟨e,f,o,i,measured_iff.mpr g.near.tests,phase,u,v,w,h.imp
    (fun a x y z => (a x y z).trans (k.1 x y z))
    (fun a x y z => (a x y z).trans (k.2 x y z))⟩

theorem orbit_recovery (d : ClosedDrawing K) :
    ∃ e f o, let Q := TableEdges K
      let T := Renew Q e f o
      MeasuredSolution Q e f o ∧ PreservesKernel Q K ∧
      SurveyInput Q T e f o ∧ OrbitReturn Q T e f o ∧
      Equivalent Q (KernelEdges T) ∧ Partners T (ReverseValue Q e T) e f o ∧
      Agree T (Reapply T e f o) ∧ (Agree K T ∨ Agree K (ReverseValue Q e T)) ∧
      (∃ i j, i≠j ∧ Opposite Q e f i j ∧ ∀ x, SupportedOrbit Q e f x ↔ x=i ∨ x=j) ∧
      (∀ x, SupportedOrbit Q e f x ↔ PhaseImage Q e x) ∧
      (∀ A, ShearGraph Q e f o A → ∀ x, TablePhase A x ↔ SupportedOrbit Q e f x) ∧
      ∀ x, SupportedOrbit Q e f x → OrbitReport Q e f x := by
  obtain ⟨e,f,o,b,lab,pr,⟨i,j,ne,neg,pair⟩,frame,read,_⟩ := triangle_recovery d
  have eq (x : X) := (supported_orbit (Q:=TableEdges K) (e:=e) (f:=f) (i:=x)).symm.trans supported_triangle
  have g := (measured_coordinates.mpr ((frame i).mp ((pair i).mpr (.inl rfl)))).1
  have t := measured_iff.mp g
  have h := t.1.geometry
  have rows := fun {A} => (shear_graph (A:=A) h.spine h.anchor
    ((dilation_abelian h.spine h.anchor).mp t.2)).mp
  obtain ⟨m,r⟩ := renew_output t
  have l := (renew_exact t).both
  refine ⟨e,f,o,spread_bootstrap g,pr,m,r,l.1,renew_partners t,
    (reapply_iff.mp (m.near.datum r)).2,?_,⟨i,j,ne,neg,fun x => (eq x).trans (pair x)⟩,?_,
    fun A v x => (read A (rows v) x).trans (eq x).symm,fun _ w => orbit_report (supported_orbit.mpr w)⟩
  · cases b
    · exact .inr fun x y z => (lab x y z).trans (l.2.2 x y z).symm
    exact .inl fun x y z => (lab x y z).trans (l.2.1 x y z).symm
  intro x
  exact ((eq x).trans (frame x)).trans
    ⟨fun s => (measured_coordinates.mpr s).2,fun r => measured_coordinates.mp ⟨g,r⟩⟩

#print axioms renew_agrees
#print axioms renew_partners
#print axioms orbit_closed
#print axioms orbit_recovery
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
