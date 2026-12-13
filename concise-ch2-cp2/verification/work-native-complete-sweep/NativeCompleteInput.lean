import NativeCompleteLoop
import NativeCompleteMotions
import NativeCompleteLength

/-! Separate geometric recognition from the comparison of the orbit diagonal with the constant row. The auxiliary incidence is only required to contain the kernel edges. -/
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

def SurveyInput (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  (∀ x y, KernelEdges K x y → Q x y) ∧ Origin Q o ∧
    (∀ x y, Radial Q e x → Q x y → Q y x) ∧
    TwoSections Q e f o ∧ ExchangeAxes Q e f ∧ MovesInto Q K e ∧
    PreservesProbes Q K ∧ ∃ M h t, NearRun Q K e f o M h t

def CompleteTest (K : X → X → X → Prop) (e f o : X) :=
  ∃ Q, SurveyInput Q K e f o ∧ OrbitReturn Q K e f o

theorem SurveyInput.symmetric (g : SurveyInput Q K e f o) (hit : Q x y) : Q y x := by
  obtain ⟨_,_,_,m,s,r,_⟩ := g.2.2.2.2.2.1 x
  obtain ⟨_,t⟩ := m.left y
  exact (m.edge t s).mpr (g.2.2.1 _ _ r ((m.edge s t).mp hit))

theorem SurveyInput.near (g : SurveyInput Q K e f o) : NearTest Q K e f o := by
  obtain ⟨edge,ho,_,sec,ax,m,keep,M,h,t,r⟩ := id g
  obtain ⟨_,k⟩ := r.1.onto o
  exact ⟨⟨ho,fun h => g.symmetric h,motion_thin ho sec ax m,sec,ax,motion_sweep m,
    _,_,slide_relation r.1,r.2.1,k⟩,edge,keep,M,h,t,r⟩

theorem exact_open : OpenTest K e f o ↔ NearTest (KernelEdges K) K e f o := by
  constructor
  · intro g
    exact ⟨g.loose,fun _ _ => id,(ProjectiveBalance.local_iff
      ((open_iff.mp g).loose.spine (open_iff.mp g).active)).mp g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2⟩
  intro g
  obtain ⟨ho,sy,thin,sec,ax,sw,_⟩ := g.1
  exact ⟨ho,sy,thin,sec,ax,sw,(ProjectiveBalance.local_iff g.spine).mpr g.2.2.1,g.2.2.2⟩

theorem datum_input (d : Datum K e f o) : SurveyInput (KernelEdges K) K e f o := by
  have j := joint_datum.mpr d
  obtain ⟨ho,sy,_,sec,ax,_,l,M,h,t,m,me,mh,stop,rule⟩ := j
  have pos : PositiveTrack (KernelEdges K) e f o h t := stop.2
  exact ⟨fun _ _ => id,ho,fun _ _ _ k => sy k,sec,ax,datum_moves d,
    (ProjectiveBalance.local_iff d.spine).mp l,M,h,t,m,me,mh,pos.diagonal,rule⟩

theorem survey_unique (d : SurveyInput Q K e f o) (b : SurveyInput P K g i j) :
    Equivalent Q P := fun x y => (d.near.edges x y).trans (b.near.edges x y).symm

#print axioms SurveyInput
#print axioms CompleteTest
#print axioms SurveyInput.symmetric
#print axioms SurveyInput.near
#print axioms exact_open
#print axioms datum_input
#print axioms survey_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
