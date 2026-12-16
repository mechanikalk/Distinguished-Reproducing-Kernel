import ProbeDirection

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

/- A polynomial estimate before division. Write y=x+g ≤ T. -/
theorem cube_delta {x y g T : Nat} (eq : y=x+g) (bound : y ≤ T) :
    y*y*y ≤ x*x*x+(3*g)*(T*T) := by
  have hx := Nat.le_trans (Nat.le_add_right x g) (Nat.le_of_eq eq.symm)
  have h := Nat.le_trans hx bound
  have z : y*y*y = x*x*x + (g*(y*y) + (g*(x*y)+g*(x*x))) := by
    have f : y*y = x*x + (g*y + g*x) := by
      calc
        y*y = x*y + g*y := by rw [← distribute, ← eq]
        _ = x*x + (g*y + g*x) := by
          rw [Nat.add_comm (g*y), ← Nat.add_assoc, Nat.mul_comm g x, ← Nat.mul_add, ← eq]
    calc
      y*y*y = x*(y*y) + g*(y*y) := by rw [← distribute, ← eq, associate]
      _ = x*(x*x) + (g*(y*y) + (g*(x*y)+g*(x*x))) := by
        rw [Nat.add_comm (g*(y*y)), ← Nat.add_assoc, ← associate g x, ← associate g x,
          Nat.mul_comm g x, associate x, associate x g x, ← Nat.mul_add x (g*y), ← Nat.mul_add x]
        exact congrArg (fun k => x*k + g*(y*y)) f
      _ = _ := by rw [associate]
  rw [z]
  have m := Nat.mul_le_mul_left g (Nat.mul_le_mul bound bound)
  have n := Nat.mul_le_mul_left g (Nat.mul_le_mul h bound)
  have k := Nat.mul_le_mul_left g (Nat.mul_le_mul h h)
  have t : (3*g)*(T*T) = g*(T*T)+(g*(T*T)+g*(T*T)) := by
    rw [associate, Nat.succ_mul, Nat.succ_mul, Nat.one_mul, Nat.add_comm]
  rw [t]
  exact Nat.add_le_add_left (Nat.add_le_add m (Nat.add_le_add n k)) _

theorem cube_cross (a b : Fr) :
    a.cube.num*b.cube.den = (a.num*b.den)*(a.num*b.den)*(a.num*b.den) := by
  change (a.num*a.num*a.num)*(b.den*b.den*b.den) = _
  rw [permute, permute a.num]

theorem cube_den (a b : Fr) :
    a.cube.den*b.cube.den = (a.den*b.den)*(a.den*b.den)*(a.den*b.den) := by
  change (a.den*a.den*a.den)*(b.den*b.den*b.den) = _
  rw [permute, permute a.den]

#print axioms cube_delta
#print axioms cube_cross
#print axioms cube_den
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
