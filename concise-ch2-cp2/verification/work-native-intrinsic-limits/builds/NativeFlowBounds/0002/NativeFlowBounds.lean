import NativeFlowBoundsAxis

/-! A modulus for squared norms of rapid codes. The first term
bounds every coordinate, including terms of the opposite sign. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed.Root
variable {X : Type} {Q : X → X → Prop} {e f i : X}
variable {c d : GaussianCode} {n k : Nat}

namespace Bounds

def cap (c : GaussianCode) := 1 + (mag c.re + mag c.im)

def Bounded (c : GaussianCode) (M : Nat) :=
  mag c.re ≤ M*c.den.succ ∧ mag c.im ≤ M*c.den.succ

theorem axis_cap {u a v b M : Nat} (hb : 0 < b)
    (close : Close u a v b 1) (hv : 1+v ≤ M) : u ≤ M*a := by
  unfold Close at close
  rw [Nat.mul_one,Nat.mul_one] at close
  apply Nat.le_of_mul_le_mul_right _ hb
  have l := Nat.mul_le_mul_right b (Nat.mul_le_mul_right a hv)
  rw [distribute, Nat.one_mul, distribute] at l
  exact Nat.le_trans (Nat.le_of_lt close)
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hb) _) l)

theorem bounded (h : Three Q e f i) {C : Nat → GaussianCode} (rapid : RapidCode Q e f C)
    (r : Nat) : Bounded (C r) (cap (C 0)) := by
  have both := axial_speed h (rapid 0 r 0 (Nat.zero_le _) (Nat.zero_le _)) 1 (Nat.le_refl _)
  have pos := Nat.succ_pos (C 0).den
  exact ⟨axis_cap pos both.1 (Nat.add_le_add_left (Nat.le_add_right _ _) _),
    axis_cap pos both.2 (Nat.add_le_add_left (Nat.le_add_left _ _) _)⟩

theorem difference (v g : Nat) :
    (v+g)*(v+g) = v*v + g*((v+g)+v) := by
  rw [distribute, Nat.mul_add v v g, Nat.mul_comm v g, Nat.add_assoc,
    Nat.add_comm (g*v), Nat.mul_add g (v+g) v]

theorem square_speed {u v M t k : Nat} (ht : 0 < t) (hu : u ≤ M*t) (hv : v ≤ M*t)
    (a : u*((M+M)*k) < t+v*((M+M)*k)) : u*u*k < t*t+v*v*k := by
  rcases Nat.le_total u v with le|ge
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul le le))
      (Nat.lt_add_of_pos_left (Nat.mul_pos ht ht))
  obtain ⟨g,rfl⟩ := gap ge
  rw [distribute, Nat.add_comm] at a
  have gt := Nat.lt_of_add_lt_add_right a
  have capsum : (v+g)+v ≤ (M+M)*t := by
    rw [distribute]
    exact Nat.add_le_add hu hv
  have err : g*((v+g)+v)*k < t*t := by
    have capg := Nat.mul_le_mul_right k (Nat.mul_le_mul_left g capsum)
    rw [associate g ((M+M)*t), interchange (M+M), ← associate g ((M+M)*k)] at capg
    exact Nat.lt_of_le_of_lt capg (Nat.mul_lt_mul_of_pos_right gt ht)
  rw [difference,distribute,Nat.add_comm]
  exact Nat.add_lt_add_right err _

theorem coordinate {u a v b M k : Nat} (ha : 0 < a) (hb : 0 < b)
    (hu : u ≤ M*a) (hv : v ≤ M*b)
    (near : Close u a v b ((M+M)*k)) :
    u*u*(b*b)*k < a*a*(b*b)+v*v*(a*a)*k := by
  have left := Nat.mul_le_mul_right b hu
  have right := Nat.mul_le_mul_right a hv
  rw [associate] at left
  rw [associate, Nat.mul_comm b a] at right
  rw [permute u u b b,permute a a b b,permute v v a a]
  exact square_speed (Nat.mul_pos ha hb) left right near

theorem together {A B U V T k : Nat}
    (x : A*(k+k) < T+U*(k+k)) (y : B*(k+k) < T+V*(k+k)) :
    (A+B)*k < T+(U+V)*k := by
  have both := Nat.add_lt_add x y
  rw [Nat.mul_add, Nat.mul_add B, Nat.mul_add U, Nat.mul_add V,
    Nat.add_add_add_comm (A*k), Nat.add_add_add_comm T, Nat.add_add_add_comm (U*k),
    ← Nat.add_add_add_comm T] at both
  rw [distribute,distribute]
  exact Nat.lt_of_not_le (fun bad => Nat.not_le_of_gt both (Nat.add_le_add bad bad))

def precision (M k : Nat) := (M+M)*(k+k)

theorem norm_close (h : Three Q e f i) {M : Nat} (bc : Bounded c M) (bd : Bounded d M)
    (a : PointNear Q e f c d n) (speed : precision M k * precision M k ≤ n.succ) :
    Close (size c) (den c) (size d) (den d) k := by
  obtain ⟨x,y⟩ := axial_speed h a _ speed
  have pc := Nat.succ_pos c.den
  have pd := Nat.succ_pos d.den
  have first := coordinate pc pd bc.1 bd.1 x
  have second := coordinate pc pd bc.2 bd.2 y
  unfold Close size den
  rw [distribute,distribute (mag d.re*mag d.re)]
  exact together first second

end Bounds

theorem norm_speed (h : Three Q e f i) {C : Nat → GaussianCode} (rapid : RapidCode Q e f C) :
    ∃ F, Modulus (fun n => size (C n)) (fun n => den (C n)) F := by
  let speed := Bounds.precision (Bounds.cap (C 0))
  refine ⟨fun k => speed k * speed k, ?_⟩
  intro k r s hr hs
  exact Bounds.norm_close h (Bounds.bounded h rapid r) (Bounds.bounded h rapid s)
    (rapid _ r s hr hs) (Nat.le_succ _)

#print axioms Bounds.bounded
#print axioms Bounds.square_speed
#print axioms Bounds.together
#print axioms Bounds.norm_close
#print axioms norm_speed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
