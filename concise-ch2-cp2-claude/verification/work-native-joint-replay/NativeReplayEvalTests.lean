import NativeReplayEval
import NativeReplayIntegerNear

/-! Use the point comparisons for the code, the positive tolerance
and the index threshold. The comparison with the earlier definitions
holds for every candidate imaginary mark. -/
set_option genInjectivity false
set_option maxHeartbeats 1600000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Difference Plus)
variable {X : Type}

def PointEncoded (Q : X → X → Prop) (e f i : X) (c : GaussianCode) (x : X) :=
  ∃ t, PointEval Q e f t c ∧ GaussianTerm.Draw Q e f i t x

def PointWithin (Q : X → X → Prop) (e f i x y : X) (c : GaussianCode) :=
  ∃ d a w b r, Difference Q e f x y d ∧ NormGraph Q e f d a ∧
    NormGraph Q e f w b ∧ Plus Q e f a b r ∧ PointEncoded Q e f i c r

def PointTends (Q : X → X → Prop) (e f i : X) (u : Nat → X) (x : X) :=
  ∀ c : GaussianCode, PointPositive Q e f c → ∃ N, ∀ n,
    PointNatLE Q e f N n → u n=x ∨ PointWithin Q e f i (u n) x c

variable {Q : X → X → Prop} (C : ChartMap Q)

theorem point_encoded_iff (i : X) (c : GaussianCode) (x : X) :
    PointEncoded Q C.E C.F i c x ↔ Encoded Q C.E C.F i c x :=
  exists_congr fun t => and_congr (point_eval_iff C t c) Iff.rfl

theorem point_within_iff (i x y : X) (c : GaussianCode) :
    PointWithin Q C.E C.F i x y c ↔ Within Q C.E C.F i x y c := by
  simp only [PointWithin,Within,point_encoded_iff C]

theorem point_tends_iff (i : X) (u : Nat → X) (x : X) :
    PointTends Q C.E C.F i u x ↔ Tends Q C.E C.F i u x := by
  simp only [PointTends,Tends,point_positive_iff C,point_nat_le_iff C,point_within_iff C]

theorem point_encoded_same (i : X) {c d : GaussianCode} (h : PointCode.Same Q C.E C.F c d)
    (x : X) : PointEncoded Q C.E C.F i c x ↔ PointEncoded Q C.E C.F i d x :=
  exists_congr fun t => and_congr (point_eval_same C h t) Iff.rfl

/-- Calibration ensures that every code has a unique geometric value. -/
theorem point_encoded_unique {e f i : X} (h : Calibrates Q e f i) (hb : ¬ Box Q)
    (c : GaussianCode) : ∃ x, PointEncoded Q e f i c x ∧
      ∀ y, PointEncoded Q e f i c y → y=x := by
  obtain ⟨D,rfl,rfl,rfl,_⟩ := h.chart hb
  have eq (x : X) := (point_encoded_iff D (D.axisPoint NativeCauchyScalars.imag) c x).trans
    ((encoded_iff c).trans (chart_written D c.value x))
  exact ⟨_,(eq _).mpr rfl,fun y => (eq y).mp⟩

#print axioms PointEncoded
#print axioms PointWithin
#print axioms PointTends
#print axioms point_encoded_iff
#print axioms point_within_iff
#print axioms point_tends_iff
#print axioms point_encoded_unique
end Concise.NativeIncidenceDiagram
