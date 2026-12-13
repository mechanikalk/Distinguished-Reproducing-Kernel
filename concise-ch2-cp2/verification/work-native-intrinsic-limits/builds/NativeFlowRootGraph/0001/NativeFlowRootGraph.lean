import NativeFlowRoot
import NativeFlowLimit

/-! The two endpoints need representatives only for the individual
multiplication and conjugation tests. Their common limit is obtained
directly from the interleaved codes. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open Seed.Root (distribute associate interchange permute)

open NativeIncidencePlane (Conjugate Times)
variable {X : Type} {Q : X → X → Prop} {e f i z : X} {A D F : Nat → Nat}

theorem graph_square (h : Three Q e f i) (g : Continuity Q e f i)
    (pos : ∀ n, 0 < D n) (ge : ∀ n, D n ≤ A n) (speed : Modulus A D F)
    (l : Arrive Q e f i (fun n => Root.realCode (A n) (D n)) z) :
    ∃ x, Conjugate Q e f x x ∧ Times Q e f x x z := by
  let C := Moving.sample pos ge F
  let T := fun k => Root.realCode (A (Moving.index F k)) (D (Moving.index F k))
  have rap := Moving.rapid pos ge h speed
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
    exact Moving.exact_product h (Moving.window pos ge F k) (pos _) ha hb hc
  refine ⟨x,g.star lo lo ?_,g.times lo hi target ?_⟩
  · intro k
    obtain ⟨a,_,_,ha,_,_,star,_⟩ := each k
    exact ⟨a,a,ha,ha,star⟩
  · intro k
    obtain ⟨a,b,c,ha,hb,hc,_,mul⟩ := each k
    exact ⟨a,b,c,ha,hb,hc,mul⟩

#print axioms graph_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
