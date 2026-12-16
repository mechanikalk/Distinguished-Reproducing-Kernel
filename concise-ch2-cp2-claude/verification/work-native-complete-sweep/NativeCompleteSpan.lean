import NativeCompleteWalk
import NativeCompletePair

/-! A complete walk is forced to have two steps. This works for arbitrary responses on steps and any class of eligible nonzero points. -/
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

def Visited (Q : X → X → Prop) (B : X → Prop) (A : X → X → X → X → Prop)
    (o t : X) (W : X → Prop) (x u : X) :=
  (x=o ∧ u=t ∧ ∀ z, W z) ∨
  (B x ∧ A o x t u ∧ ∀ z, W z ↔ Same Q x o z) ∨
  (∃ y v, B y ∧ B x ∧ Same Q y o x ∧ A o y t v ∧ A y x v u ∧ Exhausted Q W)

theorem Walk.visited (p : Spine Q e f o) (live : ∀ z, B z → ¬ Origin Q z)
    (d : Walk Q B A o t W x u) : Visited Q B A o t W x u := by
  apply d (Visited Q B A o t) (.inl ⟨rfl,rfl,fun _ => True.intro⟩)
  intro U y v z w path openZ chosen value
  rcases path with ⟨rfl,rfl,full⟩ | ⟨ny,prev,left⟩ | ⟨_,_,_,_,_,_,_,done⟩
  · exact .inr (.inl ⟨chosen,value,fun k => ⟨And.right,fun g => ⟨full k,g⟩⟩⟩)
  · have right := (left z).mp openZ
    refine .inr (.inr ⟨y,v,ny,chosen,right,prev,value,?_⟩)
    intro k h
    have diff := normal_span_of_live p (live _ ny) (live _ chosen) right ((left k).mp h.1) h.2
    exact diff.symm ▸ p.origin
  exact (live _ chosen (done z openZ)).elim

theorem open_direction (p : Spine Q e f o) (nx : ¬ Origin Q x) :
    ∃ z, Same Q x o z ∧ ¬ Origin Q z := by
  obtain ⟨_,m,law⟩ := silent_ray p nx
  obtain ⟨z,w⟩ := m.right e
  exact ⟨z,(law w).mpr (.inl rfl),fun k => p.unit ((m.origin w).mp k)⟩

theorem full_walk_iff (p : Spine Q e f o) (live : ∀ z, B z → ¬ Origin Q z) :
    FullWalk Q B A o t u ↔
      ∃ x y v, B x ∧ B y ∧ Same Q x o y ∧ A o x t v ∧ A x y v u := by
  constructor
  · rintro ⟨_,x,run,done⟩
    rcases run.visited p live with ⟨_,_,full⟩ | ⟨nx,_,left⟩ | ⟨y,v,ny,nx,r,a,b,_⟩
    · exact (p.unit (done e (full e))).elim
    · obtain ⟨z,h,n⟩ := open_direction p (live x nx)
      exact (n (done z ((left z).mpr h))).elim
    exact ⟨_,_,_,ny,nx,r,a,b⟩
  rintro ⟨x,y,v,nx,ny,r,a,b⟩
  have one : Walk Q B A o t (fun k => True ∧ Same Q x o k) x v :=
    Walk.start.take True.intro nx a
  refine ⟨_,_,one.take ⟨True.intro,r⟩ ny b,?_⟩
  intro z h
  have eq := normal_span_of_live p (live _ nx) (live _ ny) r h.1.2 h.2
  exact eq.symm ▸ p.origin

#print axioms Visited
#print axioms Walk.visited
#print axioms open_direction
#print axioms full_walk_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
