import NativeFlowDraw
import NativeFlowBounds
import NativeFlowRootGraph

/-! One resampling suffices for both the squared norm and its unit translate.
Every point used to compare the three terms is local to one index. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Seed.Root (distribute)

theorem Close.shift {a b c d k : Nat} (near : Close a b c d k) :
    Close (b+a) b (d+c) d k := by
  unfold Close at *
  rw [distribute b a,distribute d c,distribute (b*d),distribute (d*b),
      Nat.mul_comm d b,Nat.add_left_comm (b*d)]
  exact Nat.add_lt_add_left near _

variable {C : Nat → GaussianCode} {F : Nat → Nat}

def skip (F : Nat → Nat) (n : Nat) := n + Moving.total F n.succ

theorem skip_ge (F : Nat → Nat) (n : Nat) : n ≤ skip F n := Nat.le_add_right _ _

theorem skip_past (F : Nat → Nat) {k n : Nat} (le : k ≤ n) : F k.succ ≤ skip F n :=
  Nat.le_trans (Moving.total_le F (Nat.succ_le_succ le)) (Nat.le_add_left _ _)

def OnTime (A D : Nat → Nat) :=
  ∀ k r s, k ≤ r → k ≤ s → Close (A r) (D r) (A s) (D s) k.succ

theorem resample (m : Modulus (fun n => size (C n)) (fun n => den (C n)) F) :
    OnTime (fun n => size (C (skip F n))) (fun n => den (C (skip F n))) :=
  fun k _ _ lr ls => m k.succ _ _ (skip_past F lr) (skip_past F ls)

theorem OnTime.shift {A D : Nat → Nat} (m : OnTime A D) :
    OnTime (fun n => D n + A n) D := fun k r s lr ls => (m k r s lr ls).shift

variable (h : Three Q e f i)
include h

theorem real_speed {A D : Nat → Nat} (pos : ∀ n, 0 < D n) (m : OnTime A D) :
    RapidCode Q e f (fun n => Root.realCode (A n) (D n)) := by
  intro k r s a b
  apply Root.near_real h (pos r) (pos s) (m k r s a b)
  rw [Nat.mul_comm (D r) (D s)]
  exact m k s r b a

theorem star_arrives (g : Continuity Q e f i) (xc : Arrive Q e f i C x) :
    ∃ y, Conjugate Q e f x y ∧ Arrive Q e f i (fun n => starCode (C n)) y := by
  have speed : RapidCode Q e f (fun n => starCode (C n)) :=
    fun k r s a b => star_near h (xc.1 k r s a b)
  obtain ⟨y,l⟩ := g.finish speed
  have arr : Arrive Q e f i (fun n => starCode (C n)) y := ⟨speed,l⟩
  refine ⟨y,g.star xc arr ?_,arr⟩
  intro n
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨u,enc⟩ := encode h (C n)
  obtain ⟨v,cv⟩ := p.conjugate_exists r ((Form.at_code h).mpr enc).axis
  exact ⟨u,v,enc,star_draw h enc cv,cv⟩

theorem norm_arrives (g : Continuity Q e f i) (xc : Arrive Q e f i C x)
    (m : OnTime (fun n => size (C n)) (fun n => den (C n))) (nx : NormGraph Q e f x a) :
    Arrive Q e f i (fun n => normCode (C n)) a := by
  have speed : RapidCode Q e f (fun n => normCode (C n)) :=
    real_speed h (fun n => den_pos (C n)) m
  obtain ⟨b,l⟩ := g.finish speed
  have arr : Arrive Q e f i (fun n => normCode (C n)) b := ⟨speed,l⟩
  obtain ⟨y,cy,yc⟩ := star_arrives h g xc
  have prod : Times Q e f y x b := by
    apply g.times yc xc arr
    intro n
    obtain ⟨u,enc⟩ := encode h (C n)
    obtain ⟨v,w,cw,wx⟩ := norm_of_axis h ((Form.at_code h).mpr enc).axis
    exact ⟨w,u,v,star_draw h enc cw,enc,norm_draw h enc ⟨w,cw,wx⟩,wx⟩
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,cz,mul⟩ := nx
  obtain rfl := r.functional p.grid r.origin p.make cy cz
  exact (p.full_rays r pr).single prod mul ▸ arr

theorem step_arrives (g : Continuity Q e f i) (xc : Arrive Q e f i C x)
    (m : OnTime (fun n => size (C n)) (fun n => den (C n))) (nx : NormGraph Q e f x a)
    (inc : Plus Q e f e a b) : Arrive Q e f i (fun n => stepCode (C n)) b := by
  have speed : RapidCode Q e f (fun n => stepCode (C n)) :=
    real_speed h (fun n => den_pos (C n)) m.shift
  obtain ⟨c,l⟩ := g.finish speed
  have arr : Arrive Q e f i (fun n => stepCode (C n)) c := ⟨speed,l⟩
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,unit,one⟩ := to_arrive h (rapid_unit h)
  have sum : Plus Q e f e a c := by
    apply g.plus one (norm_arrives h g xc m nx) arr
    intro n
    obtain ⟨u,enc⟩ := encode h (C n)
    obtain ⟨v,nv⟩ := norm_of_axis h ((Form.at_code h).mpr enc).axis
    obtain ⟨w,add⟩ := p.sum_exists ho (.inl rfl) (norm_output nv)
    exact ⟨e,v,w,unit n,norm_draw h enc nv,step_draw h enc nv add,add⟩
  exact p.single ho sum inc ▸ arr

theorem square_step (g : Continuity Q e f i) (xc : Arrive Q e f i C x)
    (nx : NormGraph Q e f x a) (inc : Plus Q e f e a b) :
    ∃ y, Conjugate Q e f y y ∧ Times Q e f y y b := by
  obtain ⟨F,m⟩ := norm_speed h xc.1
  let D := fun n => den (C (skip F n))
  let A := fun n => D n + size (C (skip F n))
  have speed : Modulus A D F :=
    fun k r s a b => (m k _ _ (Nat.le_trans a (skip_ge F r)) (Nat.le_trans b (skip_ge F s))).shift
  exact graph_square h g (fun n => den_pos (C (skip F n))) (fun _ => Nat.le_add_right _ _)
    speed (step_arrives h g (xc.later _ (skip_ge F)) (resample m) nx inc)

theorem Continuity.reached (g : Continuity Q e f i) : ReachedStep Q e f i := by
  intro x a b reach nx inc
  obtain ⟨_,xr⟩ := reach
  obtain ⟨_,_,xc⟩ := to_arrive h xr
  obtain ⟨y,cy,m⟩ := square_step h g xc nx inc
  exact ⟨y,y,cy,m⟩

theorem uniform_reached (uni : Uniform Q e f i) : ReachedStep Q e f i :=
  (uniform_continuity h uni).reached h

#print axioms square_step
#print axioms Continuity.reached
#print axioms uniform_reached
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
