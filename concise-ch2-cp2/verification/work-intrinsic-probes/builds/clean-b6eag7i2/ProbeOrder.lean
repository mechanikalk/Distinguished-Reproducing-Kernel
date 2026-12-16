import ProbeBase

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

theorem Fr.refl (x : Fr) : x.le x := Nat.le_refl _
theorem Fr.total (a b : Fr) : a.le b ∨ b.le a := Nat.le_total _ _
theorem Fr.trans {a b c : Fr} (ab : a.le b) (bc : b.le c) : a.le c := by
  apply Nat.le_of_mul_le_mul_right _ b.pos
  rw [interchange,interchange c.num]
  have x := Nat.mul_le_mul_right c.den ab
  have y := Nat.mul_le_mul_right a.den bc
  rw [interchange b.num a.den] at x
  exact Nat.le_trans x y

theorem Fr.unit (a : Fr) : a.le one ↔ a.num ≤ a.den := by
  change a.num * 1 ≤ 1 * a.den ↔ _
  rw [Nat.mul_one, Nat.one_mul]

theorem Fr.mono {a b c d : Fr} (ab : a.le b) (cd : c.le d) :
    (a.mul c).le (b.mul d) := by
  change (a.num*c.num)*(b.den*d.den) ≤ (b.num*d.num)*(a.den*c.den)
  rw [permute,permute b.num]
  exact Nat.mul_le_mul ab cd

theorem Fr.times_one (a : Fr) : (a.mul one).le a := by
  change (a.num*1)*a.den ≤ a.num*(a.den*1)
  rw [Nat.mul_one, Nat.mul_one]
  exact Nat.le_refl _

theorem weight_le (b : Nat) : weight b ≤ 10 := by
  unfold weight
  split
  · exact Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl _))))
  split
  · exact Nat.le_succ _
  exact Nat.le_refl _

theorem coef_bound (b : Nat) {u : Fr} (hu : u.le one) : ((coef b).mul u).le one := by
  apply (Fr.unit _).mpr
  have g : 10 ≤ 36 := Nat.le_add_right 10 26
  exact Nat.mul_le_mul (Nat.le_trans (weight_le b) g) ((Fr.unit _).mp hu)

theorem cut_cancel {a b : Nat} (ab : b ≤ a) : a-b+b=a := by
  induction b generalizing a with
  | zero => exact rfl
  | succ b ih =>
    cases a with
    | zero => exact (Nat.not_succ_le_zero _ ab).elim
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ, ih (Nat.le_of_succ_le_succ ab)]

theorem cut_le {a b c : Nat} (h : a+b ≤ c+b) : a ≤ c := by
  induction b with
  | zero => exact h
  | succ b ih => exact ih (Nat.le_of_succ_le_succ h)

#print axioms Fr.refl
#print axioms Fr.total
#print axioms Fr.trans
#print axioms Fr.unit
#print axioms Fr.mono
#print axioms Fr.times_one
#print axioms weight_le
#print axioms coef_bound
#print axioms cut_cancel
#print axioms cut_le
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
