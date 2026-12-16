import NativeMeasureSampling

/-! The real-valued restriction of the partial native sampler has exactly
the original Bochner graph, including the integrability requirement. -/
noncomputable section
namespace Concise.NativeMeasure
open MeasureTheory
open NativeCompletedScalarAlgebra (Scalar)
open NativeCauchyComplexEquivalence (readout)
variable {Ω : Type*} [MeasurableSpace Ω]

theorem eval_real_iff (μ : Measure Ω) (f : Ω → ℝ) (r : ℝ) :
    (sampling μ).eval (fun x => ofReal (f x)) (ofReal r) ↔
    Integrable f μ ∧ (∫ x, f x ∂μ)=r := by
  change (Integrable (fun x => readout (ofReal (f x))) μ ∧
    (∫ x, readout (ofReal (f x)) ∂μ)=readout (ofReal r)) ↔ _
  simp only [readout_ofReal,integral_complex_ofReal,Complex.ofReal_inj]
  exact and_congr ⟨fun h => h.re,fun h => h.ofReal⟩ Iff.rfl

theorem ofReal_readout {a : Scalar} (h : NativeCauchyScalars.star a=a) :
    ofReal (readout a).re=a := by
  obtain ⟨r,rfl⟩ := (fixed_iff a).mp h
  rw [readout_ofReal,Complex.ofReal_re]

theorem ofReal_injective : Function.Injective ofReal := by
  intro a b h
  have he := congrArg readout h
  rw [readout_ofReal,readout_ofReal,Complex.ofReal_inj] at he
  exact he

end Concise.NativeMeasure
