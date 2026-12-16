import ProbeOrder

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

theorem Fr.flip_den (a : Fr) : (one.sub a).den = a.den := Nat.one_mul _
theorem Fr.flip_num (a : Fr) (ha : a.le one) : (one.sub a).num + a.num = a.den := by
  change 1 * a.den - a.num * 1 + a.num = _
  rw [Nat.one_mul, Nat.mul_one]
  exact cut_cancel ((Fr.unit _).mp ha)

theorem Fr.flip_bound (a : Fr) : (one.sub a).le one := by
  apply (Fr.unit _).mpr
  exact Nat.sub_le _ _

theorem Fr.flip_gap {a b : Fr} {n : Nat} (ha : a.le one) (hb : b.le one)
    (eq : b.num*a.den = a.num*b.den + n) :
    (one.sub a).num*(one.sub b).den = (one.sub b).num*(one.sub a).den + n := by
  rw [Fr.flip_den, Fr.flip_den]
  have cancel {x y m : Nat} (t : x+m=y+m) : x=y :=
    Nat.le_antisymm (cut_le (Nat.le_of_eq t)) (cut_le (Nat.le_of_eq t.symm))
  apply cancel (m:=a.num*b.den)
  rw [← distribute, a.flip_num ha, Nat.add_assoc, Nat.add_comm n, ← eq,
    ← distribute, b.flip_num hb, Nat.mul_comm]

theorem step_bound (b : Nat) (u : Fr) : (step b u).le one := by
  have v := Fr.flip_bound ((coef b).mul u)
  exact Fr.trans (Fr.mono (Fr.trans (Fr.mono v v) (Fr.times_one one)) v) (Fr.times_one one)

theorem step_down (n : Nat) {a b : Fr} (hb : b.le one) (ab : a.le b) :
    (step n b).le (step n a) := by
  have ac := coef_bound n (Fr.trans ab hb)
  have bc := coef_bound n hb
  obtain ⟨g,ge⟩ := Seed.Root.gap (Fr.mono (Fr.refl (coef n)) ab)
  have r : (one.sub ((coef n).mul b)).le (one.sub ((coef n).mul a)) := by
    unfold Fr.le
    rw [Fr.flip_gap ac bc ge]
    exact Nat.le_add_right _ _
  exact Fr.mono (Fr.mono r r) r

theorem walk_bound (w : List Nat) {a : Fr} (ha : a.le one) : (walk w a).le one := by
  cases w with
  | nil => exact ha
  | cons b t => exact step_bound b (walk t a)

theorem walk_direction (w : List Nat) :
    (∀ {a b : Fr}, b.le one → a.le b → (walk w a).le (walk w b)) ∨
    (∀ {a b : Fr}, b.le one → a.le b → (walk w b).le (walk w a)) := by
  induction w with
  | nil => exact .inl fun _ ab => ab
  | cons n w ih =>
    rcases ih with inc|dec
    · exact .inr fun hb ab => step_down n (walk_bound w hb) (inc hb ab)
    exact .inl fun hb ab => step_down n (walk_bound w (Fr.trans ab hb)) (dec hb ab)

#print axioms Fr.flip_den
#print axioms Fr.flip_num
#print axioms Fr.flip_bound
#print axioms Fr.flip_gap
#print axioms step_bound
#print axioms step_down
#print axioms walk_bound
#print axioms walk_direction
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
