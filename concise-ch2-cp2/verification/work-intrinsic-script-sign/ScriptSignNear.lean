import PositiveEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

open Concise.NativeIncidenceDiagram
open _root_.Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (distribute associate interchange permute)
open Flow Flow.Moving

variable {a b d f k j n u v : Nat}

theorem script_sign_rescale {p q s : Nat} (prod : p*q*d = a*(s*s)) (f t : Nat) :
    (p*t*(q*t))*(d*f) = (a*f*(t*t))*(s*s) := by
  rw [permute p t q t,← associate,interchange (p*q) (t*t) d,prod,
    interchange a (s*s) (t*t),interchange (a*(t*t)) (s*s) f,interchange a (t*t) f]

/-- Separate lower and upper endpoints by one unit of precision.
    The two products then differ by at least its square. This uses
    only nonnegativity, even when one of the targets is zero. -/
theorem script_sign_middle (x : Interval a d k) (y : Interval b f j)
    (cl : Close a d b f (rate n * rate n)) :
    x.lo*y.den*rate n < x.den*y.den + y.hi*x.den*rate n := by
  let s := x.den*y.den
  let t := rate n
  have ps : 0 < s := Nat.mul_pos x.positive y.positive
  apply Nat.lt_of_not_le
  intro bad
  have cmp : y.hi*x.den*t ≤ x.lo*y.den*t := Nat.le_trans (Nat.le_add_left _ _) bad
  have enlarge := Nat.mul_le_mul_right t (Nat.mul_le_mul_right y.den x.ordered)
  have lower := Nat.le_trans (Nat.mul_le_mul_right t (Nat.mul_le_mul_right x.den y.ordered))
    (Nat.le_trans cmp enlarge)
  have upper : s ≤ x.hi*y.den*t := Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans bad enlarge)
  have bound := Nat.mul_le_mul_right (x.hi*y.den*t) bad
  rw [distribute] at bound
  have I := Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left s upper)
    (Nat.mul_le_mul_left _ lower)) bound
  have L := Nat.mul_le_mul_right (d*f) I
  have p := script_sign_rescale (x.cross y) f t
  have yprod := y.cross x
  rw [Nat.mul_comm (y.lo*x.den),Nat.mul_comm y.den x.den] at yprod
  have q := script_sign_rescale yprod d t
  rw [Nat.mul_comm f d] at q
  rw [distribute,Nat.mul_comm (s*s),p,q,← distribute] at L
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right cl (Nat.mul_pos ps ps)) L

theorem script_sign_thirds {a b s n : Nat}
    (g : a*rate n < s+(s+(s+b*rate n))) : a*n.succ < s+b*n.succ := by
  apply Nat.lt_of_not_le
  intro bad
  have all := Nat.add_le_add (Nat.add_le_add bad bad) bad
  rw [Nat.add_add_add_comm s (b*n.succ) s (b*n.succ),
    Nat.add_add_add_comm (s+s),Nat.add_assoc (s+s),Nat.add_assoc s s] at all
  unfold rate at g
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add b,Nat.mul_add b] at g
  exact Nat.not_le_of_gt g all

theorem script_sign_near (x : Interval a d k) (y : Interval b f j)
    (cl : Close a d b f (rate n * rate n)) (hu : u ≤ x.hi) (hv : y.lo ≤ v)
    (hi : n ≤ (k+k).succ) (hj : n ≤ (j+j).succ) :
    u*y.den*n.succ < x.den*y.den + v*x.den*n.succ := by
  have left := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)) (x.widen y hi)
  have right := Nat.lt_of_lt_of_le (y.widen x hj)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv)) _)
  rw [Nat.mul_comm y.den x.den] at right
  have mid := Nat.lt_trans (script_sign_middle x y cl) (Nat.add_lt_add_left right _)
  exact script_sign_thirds (Nat.lt_trans left (Nat.add_lt_add_left mid _))

#print axioms script_sign_rescale
#print axioms script_sign_middle
#print axioms script_sign_thirds
#print axioms script_sign_near
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
