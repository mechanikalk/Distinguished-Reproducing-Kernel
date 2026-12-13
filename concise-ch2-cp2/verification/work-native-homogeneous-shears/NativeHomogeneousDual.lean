import NativeHomogeneousLevels

/-! Relate both orientations of a closed drawing to the geometric run. State the remaining support assumptions on the original carrier. -/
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

theorem spread_closed : ClosedDrawing K ↔
    ∃ e f o i, let Q := TableEdges K
      MeasuredPlane Q e f o ∧ PhaseImage Q e i ∧ OrbitPlane.Contact Q e f ∧
      Continuity.Cover Q e ∧ Settled Q e ∧
      (Agree K (SpreadKernel Q e f o) ∨ Agree K (SpreadPartner Q e f o)) := by
  apply triangle_closed.trans
  constructor
  · rintro ⟨e,f,i,b,⟨⟨o,t⟩,u,v,w⟩,k⟩
    obtain ⟨g,phase⟩ := measured_coordinates.mpr t
    have s := (spread_reconstruct g).both
    refine ⟨e,f,o,i,g,phase,u,v,w,?_⟩
    cases b
    · exact .inr fun x y z => (k x y z).trans (s.2.2 x y z).symm
    exact .inl fun x y z => (k x y z).trans (s.2.1 x y z).symm
  rintro ⟨e,f,o,i,g,phase,u,v,w,h⟩
  have s := (spread_reconstruct g).both
  have t := measured_coordinates.mp ⟨g,phase⟩
  rcases h with k|k
  · exact ⟨e,f,i,true,⟨⟨o,t⟩,u,v,w⟩,fun x y z => (k x y z).trans (s.2.1 x y z)⟩
  exact ⟨e,f,i,false,⟨⟨o,t⟩,u,v,w⟩,fun x y z => (k x y z).trans (s.2.2 x y z)⟩

theorem spread_recovery (d : ClosedDrawing K) :
    ∃ e f o, let Q := TableEdges K
      MeasuredSolution Q e f o ∧ PreservesKernel Q K ∧
      (∃ i j, i≠j ∧ Opposite Q e f i j ∧ ∀ x, SupportedSpread Q e f x ↔ x=i ∨ x=j) ∧
      (∀ x, SupportedSpread Q e f x ↔ PhaseImage Q e x) ∧
      (∀ A, ShearGraph Q e f o A → ∀ x, TablePhase A x ↔ SupportedSpread Q e f x) ∧
      ∀ x, SupportedSpread Q e f x → SpreadReport Q e f x := by
  obtain ⟨e,f,o,_,_,pr,⟨i,j,ne,neg,pair⟩,frame,read,_⟩ := triangle_recovery d
  have eq (x : X) := (supported_spread (Q:=TableEdges K) (e:=e) (f:=f) (i:=x)).symm.trans supported_triangle
  have g := (measured_coordinates.mpr ((frame i).mp ((pair i).mpr (.inl rfl)))).1
  have t := measured_iff.mp g
  have h := t.1.geometry
  have rows := fun {A} => (shear_graph (A:=A) h.spine h.anchor
    ((dilation_abelian h.spine h.anchor).mp t.2)).mp
  refine ⟨e,f,o,spread_bootstrap g,pr,⟨i,j,ne,neg,fun x => (eq x).trans (pair x)⟩,?_,
    fun A v x => (read A (rows v) x).trans (eq x).symm,fun _ w => spread_report (supported_spread.mpr w)⟩
  intro x
  exact ((eq x).trans (frame x)).trans
    ⟨fun s => (measured_coordinates.mpr s).2,fun r => measured_coordinates.mp ⟨g,r⟩⟩

#print axioms spread_closed
#print axioms spread_recovery
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
