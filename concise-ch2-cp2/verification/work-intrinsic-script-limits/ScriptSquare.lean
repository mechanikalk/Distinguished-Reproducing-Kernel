import ScriptDraw
import ScriptSpeed
import ScriptCode

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Concise.NativeIncidenceDiagram
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Numeral Plus Times Difference Opposite Conjugate)
open _root_.Concise.NativeIncidenceDiagram.PencilMoves (zero_axis product_axis)
open Seed Flow
variable {X : Type} {Q : X → X → Prop} {e f i : X}

/- Interleave the lower and upper samples to get one limit. The
   original NativeFlowRootGraph argument only needs the code graph. -/
variable {z a b x : X} {A D F : Nat → Nat} {C : Nat → GaussianCode}

theorem graph_square (h : Basis.Basic Q e f i) (g : Continuity Q e f i)
    (pos : ∀ n, 0 < D n) (ge : ∀ n, D n ≤ A n) (speed : Modulus A D F)
    (l : Arrive Q e f i (fun n => Root.realCode (A n) (D n)) z) :
    ∃ x, Conjugate Q e f x x ∧ Times Q e f x x z := by
  let C := Moving.sample pos ge F
  let T := fun k => Root.realCode (A (Moving.index F k)) (D (Moving.index F k))
  have rap := interleaved pos ge h speed
  obtain ⟨x,lim⟩ := g.finish rap
  have both : Arrive Q e f i C x := ⟨rap,lim⟩
  have lo := both.later (fun n => n+n) (fun _ => Nat.le_add_right _ _)
  have hi := both.later (fun n => (n+n).succ) (fun _ => Nat.le.step (Nat.le_add_right _ _))
  have target : Arrive Q e f i T z := l.later (Moving.index F) (Moving.late F)
  have each (k : Nat) :
      ∃ a b c, PointEncoded Q e f i (C (k+k)) a ∧ PointEncoded Q e f i (C (k+k).succ) b ∧
        PointEncoded Q e f i (T k) c ∧ Conjugate Q e f a a ∧ Times Q e f a b c := by
    obtain ⟨a,ha⟩ := encode h (C (k+k))
    obtain ⟨b,hb⟩ := encode h (C (k+k).succ)
    obtain ⟨c,hc⟩ := encode h (T k)
    refine ⟨a,b,c,ha,hb,hc,?_⟩
    unfold C at ha hb
    rw [Moving.low] at ha
    rw [Moving.high] at hb
    exact exact_product h (Moving.window pos ge F k) (pos _) ha hb hc
  refine ⟨x,g.star lo lo ?_,g.times lo hi target ?_⟩
  · intro k
    obtain ⟨a,_,_,ha,_,_,star,_⟩ := each k
    exact ⟨a,a,ha,ha,star⟩
  · intro k
    obtain ⟨a,b,c,ha,hb,hc,_,mul⟩ := each k
    exact ⟨a,b,c,ha,hb,hc,mul⟩


variable (h : Basis.Basic Q e f i)
include h

theorem unit_arrives : Arrive Q e f i (fun _ => ⟨1,0,0⟩) e := by
  constructor
  · intro k r s _ _
    exact near_real h (a:=1) (b:=1) (d:=1) (u:=1) (n:=k) (Nat.succ_pos _) (Nat.succ_pos _)
      (Nat.lt_add_of_pos_left (Nat.succ_pos _)) (Nat.lt_add_of_pos_left (Nat.succ_pos _))
  intro c _
  exact ⟨0,fun _ _ _ enc => .inl
    (Basis.view_single h (Basis.sound h enc) (Basis.sound h (Basis.Encoding.one h)))⟩

theorem real_speed {A D : Nat → Nat} (pos : ∀ n, 0 < D n) (m : OnTime A D) :
    RapidCode Q e f (fun n => Root.realCode (A n) (D n)) := by
  intro k r s a b
  apply near_real h (pos r) (pos s) (m k r s a b)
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
  obtain ⟨v,cv⟩ := p.conjugate_exists r (code_axis h enc)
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
    obtain ⟨v,w,cw,wx⟩ := norm_of_axis h (code_axis h enc)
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
  have one := unit_arrives h
  have sum : Plus Q e f e a c := by
    apply g.plus one (norm_arrives h g xc m nx) arr
    intro n
    obtain ⟨u,enc⟩ := encode h (C n)
    obtain ⟨v,nv⟩ := norm_of_axis h (code_axis h enc)
    obtain ⟨w,add⟩ := p.sum_exists ho (.inl rfl) (norm_output nv)
    exact ⟨e,v,w,Basis.Encoding.one h,norm_draw h enc nv,step_draw h enc nv add,add⟩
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

#print axioms graph_square
#print axioms unit_arrives
#print axioms real_speed
#print axioms star_arrives
#print axioms norm_arrives
#print axioms step_arrives
#print axioms square_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
