import NativeFlowBoundsPair

/-! Each unsigned coordinate satisfies a first-power bound at squared precision. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed.Root
variable {X : Type} {Q : X → X → Prop} {e f i : X}
variable {c d : GaussianCode} {n k : Nat}

namespace Bounds

theorem crossed_le (p : Nat × Nat) : crossed p ≤ direct p := by
  have ordered {a b : Nat} (g : b ≤ a) : a*b+b*a ≤ a*a+b*b := by
    obtain ⟨u,rfl⟩ := gap g
    rw [shifted_square]
    exact Nat.le_add_left _ _
  unfold crossed direct
  rcases Nat.le_total p.2 p.1 with ge|le
  · exact ordered ge
  · rw [Nat.add_comm, Nat.add_comm (p.1*p.1)]
    exact ordered le

def Small (p : Nat × Nat) (t n : Nat) := direct p*n.succ < t*t + crossed p*n.succ

theorem restrict {p q : Nat × Nat} {t : Nat}
    (a : (direct p+direct q)*n.succ < t*t + (crossed p+crossed q)*n.succ) :
    Small p t n := by
  rw [distribute,distribute,← Nat.add_assoc] at a
  exact Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_right n.succ (crossed_le q)) _) a)

theorem smaller {u v t : Nat} (pos : 0 < t) (test : Small (u,v) t n)
    (speed : k*k ≤ n.succ) : u*k < t + v*k := by
  rcases Nat.le_total u v with le|ge
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ le) (Nat.lt_add_of_pos_left pos)
  obtain ⟨w,rfl⟩ := gap ge
  change ((v+w)*(v+w)+v*v)*n.succ < t*t+((v+w)*v+v*(v+w))*n.succ at test
  rw [shifted_square,distribute] at test
  have sq := Nat.lt_of_add_lt_add_right test
  have lt : (w*k)*(w*k) < t*t := by
    rw [permute]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ speed) sq
  have small : w*k < t := Nat.lt_of_not_le fun bad => Nat.not_le_of_gt lt (Nat.mul_le_mul bad bad)
  rw [distribute,Nat.add_comm]
  exact Nat.add_lt_add_right small _

theorem reverse {u v t : Nat} (test : Small (u,v) t n) : Small (v,u) t n := by
  change (v*v+u*u)*n.succ < t*t+(v*u+u*v)*n.succ
  rw [Nat.add_comm, Nat.add_comm (v*u)]
  exact test

theorem unsigned {x y : Int} {a b : Nat} (pos : 0 < a*b)
    (test : Small (offset x y a b) (a*b) n) (speed : k*k ≤ n.succ) :
    Close (mag x) a (mag y) b k := by
  have mixed {u v : Nat} (g : Small (u+v,0) (a*b) n) : u*k < a*b+v*k := by
    have rate := smaller pos g speed
    rw [Nat.zero_mul, Nat.add_zero] at rate
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      (Nat.lt_of_lt_of_le rate (Nat.le_add_right _ _))
  cases x with
  | ofNat u =>
    cases y with
    | ofNat v =>
      change Small (u*b+0*a,0*b+v*a) (a*b) n at test
      rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_add] at test
      exact smaller pos test speed
    | negSucc v =>
      change Small (u*b+v.succ*a,0*b+0*a) (a*b) n at test
      rw [Nat.zero_mul,Nat.zero_mul] at test
      exact mixed test
  | negSucc u =>
    cases y with
    | ofNat v =>
      change Small (0*b+0*a,u.succ*b+v*a) (a*b) n at test
      rw [Nat.zero_mul,Nat.zero_mul] at test
      exact mixed (reverse test)
    | negSucc v =>
      change Small (0*b+v.succ*a,u.succ*b+0*a) (a*b) n at test
      rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_add] at test
      exact smaller pos (reverse test) speed

end Bounds

theorem axial_speed (h : Three Q e f i) (a : PointNear Q e f c d n) (k : Nat)
    (speed : k*k ≤ n.succ) :
    Close (mag c.re) c.den.succ (mag d.re) d.den.succ k ∧
    Close (mag c.im) c.den.succ (mag d.im) d.den.succ k := by
  have pos := Nat.mul_pos (Nat.succ_pos c.den) (Nat.succ_pos d.den)
  have g := (Bounds.near_iff h c d n).mp a
  dsimp only at g
  refine ⟨Bounds.unsigned pos (Bounds.restrict g) speed,?_⟩
  rw [Nat.add_comm,Nat.add_comm (Bounds.crossed _)] at g
  exact Bounds.unsigned pos (Bounds.restrict g) speed

#print axioms Bounds.smaller
#print axioms Bounds.unsigned
#print axioms axial_speed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
