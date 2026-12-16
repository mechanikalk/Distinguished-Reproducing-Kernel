import ProbeWidth

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Probes
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

def Mesh (a b : Fr) (k : Nat) :=
  a.num*b.den*k < a.den*b.den + b.num*a.den*k

theorem mesh_of_le {a b : Fr} (ab : a.le b) (k : Nat) : Mesh a b k :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ab)
    (Nat.lt_add_of_pos_left (Nat.mul_pos a.pos b.pos))

theorem mesh_left {a b u : Fr} {k : Nat} (ua : u.le a) (ab : Mesh a b k) : Mesh u b k := by
  have d := Nat.mul_lt_mul_of_pos_right ab u.pos
  apply Nat.lt_of_not_le
  intro bad
  have r := Nat.mul_le_mul_right a.den bad
  rw [distribute,interchange u.den, interchange (b.num*u.den), interchange b.num u.den,
      interchange (u.num*b.den), interchange u.num] at r
  rw [distribute,interchange a.den, Nat.mul_comm a.den u.den, interchange (b.num*a.den),
      interchange (a.num*b.den), interchange a.num] at d
  exact Nat.not_le_of_gt d (Nat.le_trans r (Nat.mul_le_mul_right k (Nat.mul_le_mul_right b.den ua)))

theorem mesh_right {a b u : Fr} {k : Nat} (bu : b.le u) (ab : Mesh a b k) : Mesh a u k := by
  have d := Nat.mul_lt_mul_of_pos_right ab u.pos
  apply Nat.lt_of_not_le
  intro bad
  have r := Nat.mul_le_mul_right b.den bad
  rw [distribute,interchange a.den,interchange (u.num*a.den),interchange u.num,
      interchange (a.num*u.den)] at r
  rw [distribute,interchange (b.num*a.den),interchange b.num,interchange (a.num*b.den),
      interchange a.num b.den] at d
  exact Nat.not_le_of_gt d (Nat.le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right k (Nat.mul_le_mul_right a.den bu)) _) r)

theorem narrow_mesh {a b : Fr} {k : Nat} (ab : a.le b) (s : Narrow a b (2*k)) :
    Mesh b a k := by
  obtain ⟨g,eq⟩ := Seed.Root.gap ab
  unfold Narrow at s
  rw [eq, distribute, Nat.add_comm, Nat.add_comm (a.num*b.den*(2*k+5))] at s
  have gap := cut_le s
  have bound : g*k < a.den*b.den := by
    cases g with
    | zero => rw [Nat.zero_mul]; exact Nat.mul_pos a.pos b.pos
    | succ u =>
      rw [Nat.mul_add, ← associate, Nat.mul_comm u.succ 2, associate] at gap
      have small := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (Nat.mul_pos (Nat.succ_pos u) (Nat.succ_pos 4))) gap
      exact Nat.lt_of_not_le fun bad => Nat.not_le_of_gt small (Nat.mul_le_mul_left _ bad)
  unfold Mesh
  rw [eq,distribute,Nat.add_comm,Nat.mul_comm b.den]
  exact Nat.add_lt_add_right bound _

#print axioms Mesh
#print axioms mesh_of_le
#print axioms mesh_left
#print axioms mesh_right
#print axioms narrow_mesh
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
