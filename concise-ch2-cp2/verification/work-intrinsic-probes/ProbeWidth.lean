import ProbeCube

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

def Narrow (a b : Fr) (n : Nat) :=
  b.num*a.den*(n+5) ≤ a.num*b.den*(n+5) + 2*(a.den*b.den)

theorem shrink (b n g T : Nat) (speed : g*(n+5) ≤ 2*T) :
    (3*(weight b*36*g))*(n.succ+5) ≤ 2*((36*36)*T) := by
  have p : (3*weight b)*(n.succ+5) ≤ 36*(n+5) := by
    change (3*weight b)*(n+6) ≤ _
    apply Nat.le_trans (Nat.mul_le_mul_right (n+6) (Nat.mul_le_mul_left 3 (weight_le b)))
    change 30*(n+6) ≤ 36*(n+5)
    rw [Nat.mul_add, Nat.mul_add 36]
    exact Nat.add_le_add (Nat.mul_le_mul_right n (Nat.le_add_right 30 6)) (Nat.le_refl 180)
  calc
    _ = (36*g)*((3*weight b)*(n.succ+5)) := by
      rw [associate (weight b), ← associate 3 (weight b), Nat.mul_comm (3*weight b),
          associate (36*g)]
    _ ≤ (36*g)*(36*(n+5)) := Nat.mul_le_mul_left _ p
    _ = (36*36)*(g*(n+5)) := permute _ _ _ _
    _ ≤ (36*36)*(2*T) := Nat.mul_le_mul_left _ speed
    _ = _ := by rw [← associate, Nat.mul_comm (36*36) 2, associate]

theorem cube_narrow {a b : Fr} {g k : Nat} (hb : b.le one)
    (gap : b.num*a.den = a.num*b.den + g)
    (sp : (3*g)*(k+5) ≤ 2*(a.den*b.den)) : Narrow a.cube b.cube k := by
  have le : b.num*a.den ≤ a.den*b.den := by
    rw [Nat.mul_comm a.den]
    exact Nat.mul_le_mul_right _ ((Fr.unit _).mp hb)
  have top := Nat.mul_le_mul_right (k+5) (cube_delta gap le)
  let T := a.den*b.den
  rw [distribute, interchange (3*g)] at top
  unfold Narrow
  rw [cube_cross, cube_cross, cube_den]
  apply Nat.le_trans top
  apply Nat.add_le_add_left
  apply Nat.le_trans (Nat.mul_le_mul_right _ sp)
  change (2*T)*(T*T) ≤ 2*(T*T*T)
  rw [associate 2, associate T]
  exact Nat.le_refl _

theorem narrow_step (d : Nat) {a b : Fr} {n : Nat} (hb : b.le one) (ab : a.le b)
    (s : Narrow a b n) : Narrow (step d b) (step d a) n.succ := by
  obtain ⟨g,eq⟩ := Seed.Root.gap ab
  unfold Narrow at s
  rw [eq,distribute,Nat.add_comm, Nat.add_comm (a.num*b.den*(n+5))] at s
  have bound := shrink d n g _ (cut_le s)
  have cp : ((coef d).mul b).num*((coef d).mul a).den =
      ((coef d).mul a).num*((coef d).mul b).den + weight d*36*g := by
    change (weight d*b.num)*(36*a.den) = (weight d*a.num)*(36*b.den) + _
    rw [permute, permute (weight d) a.num, eq, Nat.mul_add]
  have rev := Fr.flip_gap (coef_bound d (Fr.trans ab hb)) (coef_bound d hb) cp
  apply cube_narrow (Fr.flip_bound _) rev
  rw [Fr.flip_den, Fr.flip_den]
  change _ ≤ 2*((36*b.den)*(36*a.den))
  rw [permute, Nat.mul_comm b.den a.den]
  exact bound

#print axioms Narrow
#print axioms shrink
#print axioms cube_narrow
#print axioms narrow_step
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
