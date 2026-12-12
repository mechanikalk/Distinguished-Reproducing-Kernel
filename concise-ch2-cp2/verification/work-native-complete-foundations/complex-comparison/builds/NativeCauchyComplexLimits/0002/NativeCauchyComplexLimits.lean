import NativeCauchyScalarField
import NativeGaussianComplexBridge
import Mathlib.Topology.MetricSpace.Cauchy

/-! Legacy comparison only: actual Gaussian Cauchy sequences converge in the
existing complex realization. This file uses Mathlib completeness to compare
two carriers; the independent native completeness proof does not import it. -/
noncomputable section
set_option maxHeartbeats 0
namespace Concise.NativeCauchyComplexLimits
open Filter
open scoped Topology
open NativeCauchyScalars (Seq Sequence Cauchy Equivalent constant)
open NativeGaussianComplexBridge (toComplex)
abbrev Gaussian := NativeGaussianRational.Scalar

theorem read_add (a b : Gaussian) : toComplex (a+b)=toComplex a+toComplex b :=
  NativeGaussianComplexBridge.toComplex_add a b
theorem read_neg (a : Gaussian) : toComplex (-a)= -toComplex a :=
  NativeGaussianComplexBridge.toComplex_neg a
theorem read_mul (a b : Gaussian) : toComplex (a*b)=toComplex a*toComplex b :=
  NativeGaussianComplexBridge.toComplex_mul a b
theorem read_sub (a b : Gaussian) : toComplex (a-b)=toComplex a-toComplex b :=
  NativeGaussianComplexBridge.toComplex_sub a b
theorem read_zero : toComplex (0 : Gaussian)=0 := NativeGaussianComplexBridge.toComplex_zero
theorem read_one : toComplex (1 : Gaussian)=1 := NativeGaussianComplexBridge.toComplex_one

theorem distance_square (a b : Gaussian) :
    dist (toComplex a) (toComplex b)^2=(NativeGaussianRational.norm (a-b) : ℝ) := by
  rw [dist_eq_norm,← Complex.normSq_eq_norm_sq,← read_sub,NativeGaussianComplexBridge.normSq_toComplex]

theorem rational_cauchy_iff (f : Seq) : Cauchy f ↔ CauchySeq (fun n => toComplex (f n)) := by
  constructor
  · intro hf
    apply Metric.cauchySeq_iff.mpr
    intro epsilon he
    obtain ⟨q,hq0,hqe⟩ := exists_rat_btwn (sq_pos_of_pos he)
    have hq : (0 : Rat)<q := by exact_mod_cast hq0
    obtain ⟨N,hN⟩ := hf q hq
    refine ⟨N,fun m hm n hn => ?_⟩
    have h := hN m n hm hn
    have hr : (NativeGaussianRational.norm (f m-f n) : ℝ)<(q : ℝ) := by exact_mod_cast h
    rw [← distance_square] at hr
    nlinarith [(show 0 ≤ dist (toComplex (f m)) (toComplex (f n)) from dist_nonneg)]
  · intro hf epsilon he
    have he' : (0 : ℝ)<(epsilon : ℝ) := by exact_mod_cast he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf (Real.sqrt epsilon) (Real.sqrt_pos.mpr he')
    refine ⟨N,fun m n hm hn => ?_⟩
    have h := hN m hm n hn
    have hsq : dist (toComplex (f m)) (toComplex (f n))^2 < (epsilon : ℝ) := by
      nlinarith [Real.sq_sqrt (le_of_lt he'),(show 0 ≤ dist (toComplex (f m)) (toComplex (f n)) from dist_nonneg)]
    rw [distance_square] at hsq
    exact_mod_cast hsq

def limit (f : Sequence) : ℂ :=
  Classical.choose (cauchySeq_tendsto_of_complete ((rational_cauchy_iff f.values).mp f.cauchy))

theorem tendsto_limit (f : Sequence) : Tendsto (fun n => toComplex (f.values n)) atTop (𝓝 (limit f)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete ((rational_cauchy_iff f.values).mp f.cauchy))

theorem equivalent_iff_difference_tends_zero (f g : Seq) : Equivalent f g ↔
    Tendsto (fun n => toComplex (f n)-toComplex (g n)) atTop (𝓝 0) := by
  constructor
  · intro h
    apply Metric.tendsto_atTop.mpr
    intro epsilon he
    obtain ⟨q,hq0,hqe⟩ := exists_rat_btwn (sq_pos_of_pos he)
    have hq : (0 : Rat)<q := by exact_mod_cast hq0
    obtain ⟨N,hN⟩ := h q hq
    refine ⟨N,fun n hn => ?_⟩
    have hr : (NativeGaussianRational.norm (f n-g n) : ℝ)<(q : ℝ) := by exact_mod_cast hN n hn
    have hs : dist (toComplex (f n)-toComplex (g n)) 0 ^2 =
        (NativeGaussianRational.norm (f n-g n) : ℝ) := by
      simpa only [dist_eq_norm,sub_zero] using distance_square (f n) (g n)
    rw [← hs] at hr
    nlinarith [(show 0 ≤ dist (toComplex (f n)-toComplex (g n)) 0 from dist_nonneg)]
  · intro h epsilon he
    have he' : (0 : ℝ)<(epsilon : ℝ) := by exact_mod_cast he
    have ht := Complex.continuous_normSq.tendsto 0 |>.comp h
    change Tendsto (fun n => Complex.normSq (toComplex (f n)-toComplex (g n))) atTop (𝓝 (Complex.normSq 0)) at ht
    have hs : Tendsto (fun n => (NativeGaussianRational.norm (f n-g n) : ℝ)) atTop (𝓝 0) := by
      simpa only [← read_sub,NativeGaussianComplexBridge.normSq_toComplex,Complex.normSq_zero] using ht
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually (gt_mem_nhds he'))
    exact ⟨N,fun n hn => by exact_mod_cast hN n hn⟩

theorem limit_eq_iff (f g : Sequence) : limit f=limit g ↔ Equivalent f.values g.values := by
  have ht := (tendsto_limit f).sub (tendsto_limit g)
  constructor
  · intro h
    apply (equivalent_iff_difference_tends_zero f.values g.values).mpr
    simpa only [h,sub_self] using ht
  · intro h
    have hz := (equivalent_iff_difference_tends_zero f.values g.values).mp h
    have he : limit f-limit g=0 := tendsto_nhds_unique ht hz
    exact sub_eq_zero.mp he

theorem limit_constant (a : Gaussian) : limit (NativeCauchyScalars.sequenceConstant a)=toComplex a :=
  tendsto_nhds_unique (tendsto_limit _) tendsto_const_nhds

theorem limit_add (a b : Sequence) : limit (NativeCauchyScalars.sequenceAdd a b)=limit a+limit b := by
  apply tendsto_nhds_unique (tendsto_limit _)
  simpa only [NativeCauchyScalars.sequenceAdd,read_add] using (tendsto_limit a).add (tendsto_limit b)

theorem limit_neg (a : Sequence) : limit (NativeCauchyScalars.sequenceNeg a)= -limit a := by
  apply tendsto_nhds_unique (tendsto_limit _)
  simpa only [NativeCauchyScalars.sequenceNeg,read_neg] using (tendsto_limit a).neg

theorem limit_mul (a b : Sequence) : limit (NativeCauchyScalars.sequenceMul a b)=limit a*limit b := by
  apply tendsto_nhds_unique (tendsto_limit _)
  simpa only [NativeCauchyScalars.sequenceMul,read_mul] using (tendsto_limit a).mul (tendsto_limit b)

theorem limit_star (a : Sequence) : limit (NativeCauchyScalars.sequenceStar a)=star (limit a) := by
  apply tendsto_nhds_unique (tendsto_limit _)
  simpa only [NativeCauchyScalars.sequenceStar,NativeGaussianComplexBridge.toComplex_star] using (tendsto_limit a).star

end Concise.NativeCauchyComplexLimits
