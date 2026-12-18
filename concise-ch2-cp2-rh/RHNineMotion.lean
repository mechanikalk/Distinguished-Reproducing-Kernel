import RHNineReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Nine

/-- The ordinary dot product on the nine points is anisotropic.
    The quarter-turn sends each point to a perpendicular point and
    preserves every comparison of two points. -/
theorem nine_metric :
    (∀ x, dot x x = F.z ↔ x = O) ∧ (∀ x, dot x (turn x) = F.z) ∧
    (∀ x y, dot (turn x) (turn y) = dot x y) := by
  have signs (a b : F) : times (neg a) (neg b) = times a b := by
    cases a <;> cases b <;> rfl
  have swap (a b : F) : plus a b = plus b a := by
    cases a <;> cases b <;> rfl
  refine ⟨anisotropic,perpendicular,?_⟩
  intro x y
  exact (plus_congr (signs x.2 y.2) (rfl : times x.1 y.1 = times x.1 y.1)).trans
    (swap _ _)

/-- The same motion works on both faces. Every point except the
    blank has exact period four, with the output labels fixed. -/
theorem nine_turn (s : Bool) :
    Bridge (Links (table s)) (Links (table s)) (fun x y => turn x = y) ∧
    KeepsLabels (table s) (fun x y => turn x = y) ∧
    (∀ x, turn (turn (turn (turn x))) = x) ∧
    (∀ x, x ≠ O → turn x ≠ x ∧ turn (turn x) ≠ x ∧ turn (turn (turn x)) ≠ x) := by
  have four (x : Pt) : turn (turn (turn (turn x))) = x := by
    rcases x with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  have isometry := nine_metric.2.2
  refine ⟨⟨fun x => ⟨turn x,rfl⟩,fun y => ⟨turn (turn (turn y)),four y⟩,?_⟩,?_,four,?_⟩
  · rintro x y u v rfl rfl
    exact ⟨fun h => nine_link.mpr ((isometry x y).trans (nine_link.mp h)),
      fun h => nine_link.mpr ((isometry x y).symm.trans (nine_link.mp h))⟩
  · rintro x y u v rfl rfl z
    have same : entry s (turn x) (turn y) = entry s x y :=
      congrArg (fun a => axis (plus F.p (signed s a))) (isometry x y)
    exact ⟨fun h => h.trans same.symm,fun h => h.trans same⟩
  rintro ⟨a,b⟩
  cases a <;> cases b <;> decide

/-- A geometric quarter-turn exists even though no scalar on the
    recovered axis squares to the negative unit. -/
theorem nine_no_scalar_turn (s : Bool) :
    ¬ ∃ a, CalMul (CalAxis (E s)) (E s) I O a a (axis .m) := by
  rintro ⟨a,h⟩
  obtain ⟨b,rfl,eq⟩ := nine_mul.mp h
  have impossible : F.m ≠ times b b := by cases b <;> decide
  exact impossible (congrArg Prod.fst eq)

#print axioms nine_metric
#print axioms nine_turn
#print axioms nine_no_scalar_turn
end Nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
