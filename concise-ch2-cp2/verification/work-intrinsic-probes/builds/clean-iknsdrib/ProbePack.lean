import ProbeOrder

/- Affinely embed each component n/d in [1/2, 3/4] using one common bound. -/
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

def pack (M n d : Nat) (p : 0 < M) (q : 0 < d) : Fr :=
  rat ((2*M)*d+n) ((4*M)*d) (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) p) q)

theorem pack_inside {M n d : Nat} (p : 0 < M) (q : 0 < d) (bound : n ≤ M*d) :
    inside (pack M n d p q) := by
  constructor
  · change 1*((4*M)*d) ≤ ((2*M)*d+n)*2
    rw [Nat.one_mul, associate 4, associate 2, distribute, Nat.mul_comm (2*(M*d)), ← associate 2 2]
    exact Nat.le_add_right _ _
  change ((2*M)*d+n)*4 ≤ 3*((4*M)*d)
  have m : 2*(M*d)+n ≤ 3*(M*d) := by
    change 2*(M*d)+n ≤ (2+1)*(M*d)
    rw [distribute, Nat.one_mul]
    exact Nat.add_le_add_left bound _
  rw [associate 2, associate 4, ← associate 3 4, Nat.mul_comm 3 4, associate 4 3,
    Nat.mul_comm 4 (3*(M*d))]
  exact Nat.mul_le_mul_right _ m

def idx (n : Nat) := n.succ*n.succ

theorem idx_ge (n : Nat) : n ≤ idx n :=
  Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem idx_mono {a b : Nat} (h : a ≤ b) : idx a ≤ idx b :=
  Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ h)

#print axioms pack
#print axioms pack_inside
#print axioms idx
#print axioms idx_ge
#print axioms idx_mono
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
