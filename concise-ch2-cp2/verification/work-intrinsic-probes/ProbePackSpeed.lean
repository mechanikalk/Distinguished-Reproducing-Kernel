import ProbePack

/- The same subsequence works for all four nonnegative contributions.
   Read each comparison at squared precision before packing the sample. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidenceDiagram
namespace Probes
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)
variable {X : Type} {Q : X → X → Prop} {e f i : X} {C : Nat → GaussianCode}

theorem split_close {x y : Int} {a b n k : Nat} (pos : 0 < a*b)
    (test : Bounds.Small (Bounds.offset x y a b) (a*b) n) (speed : k*k ≤ n.succ) :
    Close (integer_pair (.lit x)).1 a (integer_pair (.lit y)).1 b k ∧
    Close (integer_pair (.lit x)).2 a (integer_pair (.lit y)).2 b k := by
  have zero (v : Nat) : Close 0 a v b k := by
    unfold Close
    rw [Nat.zero_mul,Nat.zero_mul]
    exact Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
  cases x with
  | ofNat u =>
    have r := Bounds.smaller pos test speed
    change (u*b+(integer_pair (.lit y)).2*a)*k <
      a*b+(0*b+(integer_pair (.lit y)).1*a)*k at r
    rw [Nat.zero_mul, Nat.zero_add] at r
    exact ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) r, zero _⟩
  | negSucc u =>
    have r := Bounds.smaller pos (Bounds.reverse test) speed
    change (u.succ*b+(integer_pair (.lit y)).1*a)*k <
      a*b+(0*b+(integer_pair (.lit y)).2*a)*k at r
    rw [Nat.zero_mul, Nat.zero_add] at r
    exact ⟨zero _, Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) r⟩

theorem parts_close (h : Three Q e f i) {c d : GaussianCode} {n k : Nat}
    (near : PointNear Q e f c d n) (speed : k*k ≤ n.succ) :
    (Close (integer_pair (.lit c.re)).1 c.den.succ (integer_pair (.lit d.re)).1 d.den.succ k ∧
     Close (integer_pair (.lit c.re)).2 c.den.succ (integer_pair (.lit d.re)).2 d.den.succ k) ∧
    (Close (integer_pair (.lit c.im)).1 c.den.succ (integer_pair (.lit d.im)).1 d.den.succ k ∧
     Close (integer_pair (.lit c.im)).2 c.den.succ (integer_pair (.lit d.im)).2 d.den.succ k) := by
  have pos := Nat.mul_pos (Nat.succ_pos c.den) (Nat.succ_pos d.den)
  have g := (Bounds.near_iff h c d n).mp near
  dsimp only at g
  refine ⟨split_close pos (Bounds.restrict g) speed, ?_⟩
  rw [Nat.add_comm, Nat.add_comm (Bounds.crossed _)] at g
  exact split_close pos (Bounds.restrict g) speed

theorem affine_close {x y a b k : Nat} (H K : Nat) (hk : 0 < K) (near : Close x a y b k) :
    Close (H*a+x) (K*a) (H*b+y) (K*b) k := by
  have cross (z c d : Nat) :
      (H*c+z)*(K*d)*k = H*K*(c*d)*k + K*(z*d*k) := by
    rw [distribute, permute, Nat.mul_comm z, interchange K d z, distribute (H*K*(c*d)),
      associate K z, associate K (z*d)]
  have small := Nat.mul_lt_mul_of_pos_left near hk
  rw [Nat.mul_add] at small
  have err : K*(a*b) ≤ K*K*(a*b) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hk)
  unfold Close
  rw [cross, cross, Nat.mul_comm b a, permute K a, Nat.add_left_comm (K*K*(a*b))]
  exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le small (Nat.add_le_add_right err _)) _

def packed {M : Nat} (p : 0 < M) (C : Nat → GaussianCode) (j : GaussianCode → Nat) (n : Nat) : Fr :=
  pack M (j (C (idx n))) (C (idx n)).den.succ p (Nat.succ_pos _)

theorem pack_one_speed (h : Three Q e f i) {M : Nat} (p : 0 < M)
    {j : GaussianCode → Nat}
    (speed : OnTime (fun n => j (C (idx n))) (fun n => (C (idx n)).den.succ)) :
    RapidCode Q e f (fun n => (packed p C j n).code) := by
  apply real_speed h (A := fun n => (packed p C j n).num) (D := fun n => (packed p C j n).den)
    (fun n => (packed p C j n).pos)
  intro k r s kr ks
  exact affine_close (2*M) (4*M) (Nat.mul_pos (Nat.succ_pos _) p) (speed k r s kr ks)

theorem pack_speed (h : Three Q e f i) (fast : RapidCode Q e f C) {M : Nat} (p : 0 < M) :
    RapidCode Q e f (fun n => (packed p C (fun c => (integer_pair (.lit c.re)).1) n).code) ∧
    RapidCode Q e f (fun n => (packed p C (fun c => (integer_pair (.lit c.re)).2) n).code) ∧
    RapidCode Q e f (fun n => (packed p C (fun c => (integer_pair (.lit c.im)).1) n).code) ∧
    RapidCode Q e f (fun n => (packed p C (fun c => (integer_pair (.lit c.im)).2) n).code) := by
  have all := fun (k r s : Nat) (kr : k ≤ r) (ks : k ≤ s) =>
    parts_close h (fast (idx k) (idx r) (idx s) (idx_mono kr) (idx_mono ks))
      (k := k.succ) (Nat.le_succ _)
  exact ⟨pack_one_speed h p (fun k r s a b => (all k r s a b).1.1),
    pack_one_speed h p (fun k r s a b => (all k r s a b).1.2),
    pack_one_speed h p (fun k r s a b => (all k r s a b).2.1),
    pack_one_speed h p (fun k r s a b => (all k r s a b).2.2)⟩

theorem cap_pos (c : GaussianCode) : 0 < Bounds.cap c :=
  Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)

theorem parts_le (x : Int) : (integer_pair (.lit x)).1 ≤ mag x ∧
    (integer_pair (.lit x)).2 ≤ mag x := by
  cases x with
  | ofNat _ => exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  | negSucc _ => exact ⟨Nat.zero_le _, Nat.le_refl _⟩

theorem packed_inside (h : Three Q e f i) (fast : RapidCode Q e f C) (n : Nat) :
    inside (packed (cap_pos (C 0)) C (fun c => (integer_pair (.lit c.re)).1) n) ∧
    inside (packed (cap_pos (C 0)) C (fun c => (integer_pair (.lit c.re)).2) n) ∧
    inside (packed (cap_pos (C 0)) C (fun c => (integer_pair (.lit c.im)).1) n) ∧
    inside (packed (cap_pos (C 0)) C (fun c => (integer_pair (.lit c.im)).2) n) := by
  have bounds := Bounds.bounded h fast (idx n)
  have r := parts_le (C (idx n)).re
  have t := parts_le (C (idx n)).im
  exact ⟨pack_inside _ _ (Nat.le_trans r.1 bounds.1),
    pack_inside _ _ (Nat.le_trans r.2 bounds.1),
    pack_inside _ _ (Nat.le_trans t.1 bounds.2),
    pack_inside _ _ (Nat.le_trans t.2 bounds.2)⟩

#print axioms split_close
#print axioms parts_close
#print axioms affine_close
#print axioms packed
#print axioms pack_one_speed
#print axioms pack_speed
#print axioms cap_pos
#print axioms parts_le
#print axioms packed_inside
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
