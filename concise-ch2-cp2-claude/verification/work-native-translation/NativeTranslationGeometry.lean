import NativeTranslationMeasure

/-! A single incidence at the displaced origin suffices for both measurements before any closed path condition. -/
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

def MarkedMove (Q : X → X → Prop) (e f o : X) :=
  MotionCore Q e f o ∧ ∃ a M, AlongPencil Q f M ∧ M e o ∧ M o a ∧ Q a e

def MotionGraph (Q : X → X → Prop) (e f o : X) (A : X → X → X → Prop) :=
  Agree A (MotionQ Q e f o) ∨ Agree A (MotionT Q e f o)

theorem MotionTest.marked (h : MotionTest Q e f o) : MarkedMove Q e f o := by
  obtain ⟨d,a,_,m⟩ := h
  exact ⟨d,a,_,m.1,m.2.1,m.2.2.1,m.2.2.2 _ (loop_seed Q e f o)⟩

theorem MarkedMove.frame (h : MarkedMove Q e f o) : Spine Q e f o ∧ Anchor Q e := by
  obtain ⟨d,a,M,v,r,s,k⟩ := h
  have m : PivotMove Q e f o a M := ⟨v,r,s,fun n => n _ k⟩
  have p := m.spine d
  exact ⟨p,_,_,p.origin,(p.low _).mpr (v.stays s),m.opposite d,k⟩

variable (h : MarkedMove Q e f o)
include h

theorem motion_values (x y : X) :
    (∃ q t, ReadGram Q e f o (NearForm Q e f o) x y q t ∧ ShiftAdd Q e f o t q e ∧
      ∀ u v, ReadGram Q e f o (NearForm Q e f o) x y u v → u=q ∧ v=t) ∧
    ((∃ q t, ReadGram Q e f o (FarForm Q e f o) x y q t) ↔ FreePair Q x y) := by
  obtain ⟨p,a⟩ := h.frame
  obtain ⟨q,t,m,u⟩ := metric_value p a x y
  have n := read_gram p a (near_form p) x y
  have g := (n q t).mpr m
  refine ⟨⟨q,t,g,?_,fun b c k => u b c ((n b c).mp k)⟩,
    (exists_congr fun b => exists_congr fun c => read_gram p a (far_form p) x y b c).trans
      ((projection_domains p a false x y).1.trans (signed_domains p a x y).2)⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,l⟩ := g
  exact l

theorem motion_channel : MotionGraph Q e f o A ↔ Flow.Channel Q e A := by
  obtain ⟨p,a⟩ := h.frame
  have n := read_gram p a (near_form p)
  have q (x y z : X) : MotionQ Q e f o x y z ↔ quadrance Q e true x y z :=
    exists_congr fun t => n x y z t
  have t (x y z : X) : MotionT Q e f o x y z ↔ spread Q e true x y z :=
    exists_congr fun u => n x y u z
  exact ⟨fun v => v.imp (fun r x y z => (r x y z).trans (q x y z))
    (fun r x y z => (r x y z).trans (t x y z)),
    fun v => v.imp (fun r x y z => (r x y z).trans (q x y z).symm)
    (fun r x y z => (r x y z).trans (t x y z).symm)⟩

#print axioms MarkedMove
#print axioms MotionGraph
#print axioms MotionTest.marked
#print axioms MarkedMove.frame
#print axioms motion_values
#print axioms motion_channel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
