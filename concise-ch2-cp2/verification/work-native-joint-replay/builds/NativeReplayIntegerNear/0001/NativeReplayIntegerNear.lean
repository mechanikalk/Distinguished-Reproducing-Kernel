import NativeReplayIntegerTerms

/-! Clear both positive denominators by integer term diagrams.
Products, differences, the successor of the tolerance index and the
strict comparison are all read on points. -/
set_option genInjectivity false
set_option maxHeartbeats 1400000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Numeral)
open NativeRelationSelection (orthogonal)
open IntegerTerm (denominator)
variable {X : Type} {Q : X → X → Prop}

def PointNatLE (Q : X → X → Prop) (e f : X) (n m : Nat) : Prop :=
  ∃ x, Numeral Q e f n x ∧ ∃ y, Numeral Q e f m y ∧ PointLE Q e f x y

def PointNear (Q : X → X → Prop) (e f : X) (c d : GaussianCode) (n : Nat) : Prop :=
  let x : IntegerTerm := .sub (.mul (.lit c.re) (denominator d)) (.mul (.lit d.re) (denominator c))
  let y : IntegerTerm := .sub (.mul (.lit c.im) (denominator d)) (.mul (.lit d.im) (denominator c))
  let q : IntegerTerm := .mul (denominator c) (denominator d)
  IntegerTerm.Less Q e f (.mul (.add (.mul x x) (.mul y y)) (.add (.nat n) .one)) (.mul q q)

theorem point_nat_le_iff (C : ChartMap Q) (n m : Nat) : PointNatLE Q C.E C.F n m ↔ n≤m := by
  simp only [PointNatLE,C.numeral,exists_eq_left]
  exact (point_le_iff C (n : Int) (m : Int)).trans (by omega)

theorem point_near_iff (C : ChartMap Q) (c d : GaussianCode) (n : Nat) :
    PointNear Q C.E C.F c d n ↔ GaussianCode.Near c d n := by
  unfold PointNear
  exact IntegerTerm.less_iff C _ _

theorem point_near_frame (l : Relabel (@orthogonal 2) Q) {e f : X} (h : Frame Q e f)
    (c d : GaussianCode) (n : Nat) : PointNear Q e f c d n ↔ GaussianCode.Near c d n := by
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  exact point_near_iff C c d n

theorem point_near_checks (C : ChartMap Q) :
    PointNear Q C.E C.F ⟨-1,1,1⟩ ⟨0,2,3⟩ 2 ∧
    ¬ PointNear Q C.E C.F ⟨-1,1,1⟩ ⟨0,2,3⟩ 3 ∧
    PointNear Q C.E C.F ⟨-1,1,1⟩ ⟨-2,2,3⟩ 999 := by
  simp only [point_near_iff]
  exact GaussianCode.near_checks

#print axioms PointNatLE
#print axioms PointNear
#print axioms point_nat_le_iff
#print axioms point_near_iff
#print axioms point_near_frame
#print axioms point_near_checks
end Concise.NativeIncidenceDiagram
