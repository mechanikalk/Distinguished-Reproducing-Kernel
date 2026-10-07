import SelbergZeta.InvariantOperator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Complex.Basic

/-!
Measure-theoretic forward implication of (1.1) and the averaging operation (1.2).
The invariant measure and normalized bi-invariant stabilizer measure are explicit
inputs; their geometric construction for the spaces in the paper is separate.
-/

noncomputable section

open MeasureTheory

namespace SelbergZeta

variable {G X : Type*} [Group G] [MulAction G X]

def integralOperator [MeasurableSpace X] (μ : Measure X) (k : X → X → ℂ)
    (f : X → ℂ) (x : X) : ℂ := ∫ y, k x y * f y ∂μ

theorem integralOperator_invariant [MeasurableSpace X] [MeasurableConstSMul G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ] {k : X → X → ℂ}
    (hk : IsPointPairInvariant (G := G) k) :
    IsInvariantOperator (G := G) (integralOperator μ k) := by
  intro g f x
  change (∫ y, k x y * f (g • y) ∂μ) = ∫ y, k (g • x) y * f y ∂μ
  have h := integral_smul_eq_self (μ := μ) (g := g) (fun y ↦ k (g • x) y * f y)
  simpa only [hk g] using h

/-- Stabilizer averaging, written for an arbitrary group action. -/
def groupAverage [MeasurableSpace G] (ν : Measure G) (f : X → ℂ) (x : X) : ℂ :=
  ∫ g, f (g • x) ∂ν

theorem groupAverage_invariant [MeasurableSpace G] [MeasurableMul G]
    (ν : Measure G) [ν.IsMulRightInvariant] (f : X → ℂ) (h : G) (x : X) :
    groupAverage ν f (h • x) = groupAverage ν f x := by
  simpa only [groupAverage, mul_smul] using
    integral_mul_right_eq_self (μ := ν) (fun g : G ↦ f (g • x)) h

theorem groupAverage_pullback [MeasurableSpace G] [MeasurableMul G]
    (ν : Measure G) [ν.IsMulLeftInvariant] (f : X → ℂ) (h : G) :
    groupAverage ν (fun x ↦ f (h • x)) = groupAverage ν f := by
  funext x
  simpa only [groupAverage, mul_smul] using
    integral_mul_left_eq_self (μ := ν) (fun g : G ↦ f (g • x)) h

theorem groupAverage_at_fixed_point [MeasurableSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] (o : X) (ho : ∀ g : G, g • o = o)
    (f : X → ℂ) : groupAverage ν f o = f o := by
  simp [groupAverage, ho]

theorem groupAverage_of_invariant [MeasurableSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] {f : X → ℂ}
    (hf : ∀ (g : G) x, f (g • x) = f x) : groupAverage ν f = f := by
  funext x
  simp [groupAverage, hf]

theorem groupAverage_idempotent [MeasurableSpace G] [MeasurableMul G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] (f : X → ℂ) :
    groupAverage ν (groupAverage ν f) = groupAverage ν f :=
  groupAverage_of_invariant ν (groupAverage_invariant ν f)

/-- Averaging makes every evaluation functional compatible with the group action. -/
theorem averagedFunctional_compatible [MeasurableSpace G] [MeasurableMul G]
    (ν : Measure G) [ν.IsMulLeftInvariant] (A : (X → ℂ) → ℂ)
    (f : X → ℂ) (g : G) :
    A (groupAverage ν (fun x ↦ f (g • x))) = A (groupAverage ν f) := by
  rw [groupAverage_pullback]

end SelbergZeta
