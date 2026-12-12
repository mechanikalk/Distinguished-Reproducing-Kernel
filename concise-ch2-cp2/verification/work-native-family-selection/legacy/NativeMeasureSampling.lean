import NativeSampling
import NativeCauchyComplexEquivalence
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Comparison with the original positive-measure semantics. Evaluation is
defined precisely when the readout is Bochner integrable. No finiteness or
normalization condition on the measure is needed. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace Concise.NativeMeasure
open MeasureTheory
open NativeCompletedScalarAlgebra (Scalar)
open NativeCauchyComplexEquivalence
open NativeSampling (Sampling Nonneg)
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]

def ofReal (r : ℝ) : Scalar := fromComplex (r : ℂ)

theorem readout_ofReal (r : ℝ) : readout (ofReal r)=(r : ℂ) := readout_fromComplex _

theorem ofReal_zero : ofReal 0=0 := by
  apply readout_injective
  rw [readout_ofReal,Complex.ofReal_zero,readout_zero]

theorem ofReal_one : ofReal 1=1 := by
  apply readout_injective
  rw [readout_ofReal,Complex.ofReal_one,readout_one]

theorem ofReal_add (r s : ℝ) : ofReal (r+s)=ofReal r+ofReal s := by
  apply readout_injective
  rw [readout_ofReal,Complex.ofReal_add,readout_add,readout_ofReal,readout_ofReal]

theorem ofReal_neg (r : ℝ) : ofReal (-r)= -ofReal r := by
  apply readout_injective
  rw [readout_ofReal,Complex.ofReal_neg,readout_neg,readout_ofReal]

theorem ofReal_sub (r s : ℝ) : ofReal (r-s)=ofReal r-ofReal s := by
  rw [sub_eq_add_neg,ofReal_add,ofReal_neg]
  rfl

theorem ofReal_mul (r s : ℝ) : ofReal (r*s)=ofReal r*ofReal s := by
  apply readout_injective
  rw [readout_ofReal,Complex.ofReal_mul,readout_mul,readout_ofReal,readout_ofReal]

theorem ofReal_pow (r : ℝ) (n : Nat) : ofReal (r^n)=(ofReal r)^n := by
  induction n with
  | zero => rw [pow_zero,ofReal_one]; rfl
  | succ n ih => rw [pow_succ,ofReal_mul,ih]; rfl

theorem ofReal_two : ofReal 2=2 := by
  rw [show (2 : ℝ)=1+1 from one_add_one_eq_two.symm,ofReal_add,ofReal_one]
  grind

theorem ofReal_fixed (r : ℝ) : NativeCauchyScalars.star (ofReal r)=ofReal r := by
  apply readout_injective
  rw [readout_star,readout_ofReal,Complex.star_def,Complex.conj_ofReal]

theorem fixed_iff (x : Scalar) : NativeCauchyScalars.star x=x ↔ ∃ r : ℝ, ofReal r=x := by
  constructor
  · intro h
    have hr := congrArg readout h
    rw [readout_star,Complex.star_def] at hr
    exact ⟨(readout x).re,readout_injective
      ((readout_ofReal _).trans (Complex.conj_eq_iff_re.mp hr))⟩
  · rintro ⟨r,rfl⟩
    exact ofReal_fixed r

theorem nonneg_ofReal {r : ℝ} (h : 0≤r) : Nonneg (ofReal r) := by
  have hs := Nonneg.norm (ofReal (Real.sqrt r))
  unfold NativeCompletedScalarAlgebra.star at hs
  rwa [ofReal_fixed,← ofReal_mul,Real.mul_self_sqrt h] at hs

theorem nonneg_iff (x : Scalar) : Nonneg x ↔ ∃ r : ℝ, 0≤r ∧ readout x=(r : ℂ) := by
  constructor
  · intro h
    induction h with
    | norm z =>
      refine ⟨Complex.normSq (readout z),Complex.normSq_nonneg _,?_⟩
      rw [readout_mul,readout_star,Complex.star_def,mul_comm,Complex.mul_conj]
    | add _ _ h k =>
      obtain ⟨a,ha,ea⟩ := h
      obtain ⟨b,hb,eb⟩ := k
      exact ⟨a+b,add_nonneg ha hb,by rw [readout_add,ea,eb,Complex.ofReal_add]⟩
    | mul _ _ h k =>
      obtain ⟨a,ha,ea⟩ := h
      obtain ⟨b,hb,eb⟩ := k
      exact ⟨a*b,mul_nonneg ha hb,by rw [readout_mul,ea,eb,Complex.ofReal_mul]⟩
  · rintro ⟨r,hr,he⟩
    rw [readout_injective (he.trans (readout_ofReal r).symm)]
    exact nonneg_ofReal hr

def sampling (μ : Measure Ω) : Sampling Ω where
  eval f a := Integrable (fun x => readout (f x)) μ ∧
    (∫ x, readout (f x) ∂μ)=readout a
  unique := by
    intro f a b ha hb
    exact readout_injective (ha.2.symm.trans hb.2)
  add := by
    intro f g a b hf hg
    simp only [readout_add]
    exact ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩
  scale := by
    intro c f a hf
    simp only [readout_mul]
    exact ⟨hf.1.const_mul _,(integral_const_mul (μ := μ) (readout c)
      (fun x => readout (f x))).trans (congrArg (fun z => readout c*z) hf.2)⟩
  positive := by
    intro f a hf hn
    choose g hg he using fun x => (nonneg_iff _).mp (hn x)
    refine (nonneg_iff a).mpr ⟨∫ x, g x ∂μ,integral_nonneg hg,?_⟩
    rw [← hf.2]
    simp only [he,integral_complex_ofReal]

theorem eval_of_real_integral (μ : Measure Ω) {f : Ω → ℝ} {r : ℝ}
    (h : Integrable f μ) (hr : (∫ x, f x ∂μ)=r) :
    (sampling μ).eval (fun x => ofReal (f x)) (ofReal r) := by
  change Integrable (fun x => readout (ofReal (f x))) μ ∧
    (∫ x, readout (ofReal (f x)) ∂μ)=readout (ofReal r)
  simp only [readout_ofReal,integral_complex_ofReal,hr,and_true]
  exact h.ofReal

theorem eval_component {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure Ω) (L : E →L[ℝ] ℝ) {f : Ω → E} {r : E}
    (h : Integrable f μ) (hr : (∫ x, f x ∂μ)=r) :
    (sampling μ).eval (fun x => ofReal (L (f x))) (ofReal (L r)) :=
  eval_of_real_integral μ (L.integrable_comp h) ((L.integral_comp_comm h).trans (congrArg L hr))

end Concise.NativeMeasure
