import NativeTransposeRead

/-! Fixed points of re-reading a measurement. One observed triple supplies a frame, and the empty relation is separately a fixed point. -/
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

def LiveReading (A : X → X → X → Prop) := ∃ x y z, A x y z

theorem null_return (h : ¬ LiveReading A) : CellReturn A := by
  left
  intro x y z
  constructor
  · exact fun k => (h ⟨_,_,_,k⟩).elim
  rintro ⟨a,_,_,r,_⟩
  rcases ((r.1 a).mpr rfl).1 with ⟨_,k⟩|⟨⟨_,_,k⟩,_⟩ <;> exact (h ⟨_,_,_,k⟩).elim

theorem ReadingFrame.channel (r : ReadingFrame A e f o) :
    CellReturn A ↔ Flow.Channel (Flow.Contact A) e A :=
  ⟨fun t => t.imp (fun g x y z => (g x y z).trans (r.quadrance x y z))
    (fun g x y z => (g x y z).trans (r.spread x y z)),
    fun t => t.imp (fun g x y z => (g x y z).trans (r.quadrance x y z).symm)
      (fun g x y z => (g x y z).trans (r.spread x y z).symm)⟩

theorem reading_frame (m : MotionTest Q e f o) (v : MotionGraph Q e f o A) :
    ReadingFrame A e f o :=
  let t := redraw_arithmetic m v
  ⟨t.unit,self_frame.mpr (motion_test.mp t.returns)⟩

theorem cell_fixed : LiveReading A ∧ CellReturn A ↔ Regenerates A := by
  constructor
  · rintro ⟨⟨x,y,z,k⟩,t⟩
    have frame : ∃ a i j, ReadingFrame A a i j := by
      rcases t with u|u <;> obtain ⟨_,_,_,r,_⟩ := (u _ _ _).mp k <;> exact ⟨_,_,_,r⟩
    obtain ⟨_,_,_,r⟩ := frame
    have m := motion_test.mpr (self_frame.mp r.2)
    exact ⟨_,_,_,m,(motion_channel m.marked).mpr (r.channel.mp t)⟩
  rintro ⟨a,i,j,m,v⟩
  refine ⟨?_,(reading_frame m v).channel.mpr ((motion_channel m.marked).mp v)⟩
  obtain ⟨q,t,w,_⟩ := (motion_values m.marked a a).1
  rcases v with g|g
  · exact ⟨a,a,q,(g a a q).mpr ⟨_,w⟩⟩
  exact ⟨a,a,t,(g a a t).mpr ⟨_,w⟩⟩

theorem cells_fixed : LiveReading A ∧ CellReturn A ↔
    ∃ Q e f o, SelfFrame Q e f o ∧ MotionGraph Q e f o A := by
  refine cell_fixed.trans (regenerates.trans ?_)
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (motion_test.trans self_frame.symm) Iff.rfl

theorem read_op (r : ReadingFrame A e f o)
    (op : (X → X → Prop) → X → X → X → X → X → X → Prop) :
    Agree (FromCells A op) (Redraw A op) := by
  intro x y z
  constructor
  · rintro ⟨_,_,_,k,w⟩
    exact ⟨_,_,_,(k.1 _).mpr rfl,motion_test.mpr (self_frame.mp k.2),w⟩
  rintro ⟨a,_,_,u,m,w⟩
  obtain rfl := (r.1 a).mp u
  exact ⟨_,_,_,⟨r.1,self_frame.mpr (motion_test.mp m)⟩,w⟩

theorem read_inv (r : ReadingFrame A e f o) (x y : X) :
    CellInverse A x y ↔ RedrawInverse A x y := by
  constructor
  · rintro ⟨_,_,_,k,w⟩
    exact ⟨_,_,_,(k.1 _).mpr rfl,motion_test.mpr (self_frame.mp k.2),w⟩
  rintro ⟨a,_,_,u,m,w⟩
  obtain rfl := (r.1 a).mp u
  exact ⟨_,_,_,⟨r.1,self_frame.mpr (motion_test.mp m)⟩,w⟩

#print axioms LiveReading
#print axioms null_return
#print axioms ReadingFrame.channel
#print axioms reading_frame
#print axioms cell_fixed
#print axioms cells_fixed
#print axioms read_op
#print axioms read_inv
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
