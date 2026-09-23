import BaezDuarteReduction

/-! The Báez-Duarte estimate closes the scale orbit.

The approximants `f_N` are finite combinations of the integer subfamily
`ρ_{1/n}`, so as carrier vectors they lie in the span of `natFamily`. The
estimate `‖1 − f_N‖ → 0` therefore puts the constant section in the closed
span, which is `ExactScaleClosureNat`, and `riemannHypothesis_of_exactScaleClosureNat`
then gives RH. Together with `BaezDuarteReduction` this shows that the
critical-line estimate `BaezDuarteLineEstimate` is, under RH, the whole
content of Báez-Duarte's theorem, and that `BaezDuarteEstimate` itself is a
criterion for RH. -/

noncomputable section

namespace CompactDualSpectrum

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

theorem toLp_finset_sum_mem_span {ι : Type*} (s : Finset ι) (c : ι → ℂ) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, MemLp (g i) 2 unitScaleMeasure) (V : Submodule ℂ ScaleCarrier)
    (hV : ∀ i, ∀ hi : i ∈ s, MemLp.toLp (g i) (hg i hi) ∈ V)
    (h : MemLp (fun x => ∑ i ∈ s, c i • g i x) 2 unitScaleMeasure) :
    MemLp.toLp _ h ∈ V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : MemLp.toLp (fun x : ℝ => ∑ i ∈ (∅ : Finset ι), c i • g i x) h = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [MemLp.coeFn_toLp h] with x hx
      rw [hx]
      simp
    rw [h0]
    exact V.zero_mem
  | @insert a s ha ih =>
    have hg' : ∀ i ∈ s, MemLp (g i) 2 unitScaleMeasure :=
      fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hsum : MemLp (fun x => ∑ i ∈ s, c i • g i x) 2 unitScaleMeasure :=
      memLp_finset_sum s fun i hi => (hg' i hi).const_smul (c i)
    have hsmul : MemLp (c a • g a) 2 unitScaleMeasure :=
      (hg a (Finset.mem_insert_self a s)).const_smul (c a)
    have heq : MemLp.toLp _ h =
        MemLp.toLp ((c a • g a) + fun x => ∑ i ∈ s, c i • g i x) (hsmul.add hsum) := by
      rw [MemLp.toLp_eq_toLp_iff]
      exact Filter.Eventually.of_forall fun x => by
        simp only [Pi.add_apply, Pi.smul_apply]
        rw [Finset.sum_insert ha]
    rw [heq, MemLp.toLp_add hsmul hsum]
    refine V.add_mem ?_ (ih hg' (fun i hi => hV i (Finset.mem_insert_of_mem hi)) hsum)
    rw [MemLp.toLp_const_smul (c a) (hg a (Finset.mem_insert_self a s))]
    exact V.smul_mem _ (hV a (Finset.mem_insert_self a s))

/-- The approximants lie in the span of the integer subfamily. -/
theorem baezDuarteApproximant_toLp_mem_span (N : ℕ) :
    MemLp.toLp (baezDuarteApproximant N) (baezDuarteApproximant_memLp N) ∈
      Submodule.span ℂ (Set.range natFamily) := by
  unfold baezDuarteApproximant
  refine toLp_finset_sum_mem_span (Finset.Icc 2 N) (baezDuarteWeight N)
    (fun n => nymanBeurling (1 / n)) (fun n hn => nymanBeurling_memLp (natScale n (Finset.mem_Icc.mp hn).1).2)
    _ (fun n hn => ?_) _
  exact Submodule.subset_span ⟨⟨n, (Finset.mem_Icc.mp hn).1⟩, rfl⟩

theorem norm_constantSection_sub_toLp_sq (N : ℕ) :
    ‖constantSection - MemLp.toLp (baezDuarteApproximant N) (baezDuarteApproximant_memLp N)‖ ^ 2 =
      ∫ x, ‖(1 : ℂ) - baezDuarteApproximant N x‖ ^ 2 ∂unitScaleMeasure := by
  have hmem : MemLp (fun x : ℝ => (1 : ℂ) - baezDuarteApproximant N x) 2 unitScaleMeasure :=
    (memLp_const 1).sub (baezDuarteApproximant_memLp N)
  have hsub : constantSection - MemLp.toLp (baezDuarteApproximant N) (baezDuarteApproximant_memLp N) =
      MemLp.toLp _ hmem := by
    unfold constantSection
    rw [← MemLp.toLp_sub]
    rfl
  rw [hsub]
  have h1 := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (MemLp.toLp _ hmem)).symm
  have h2 : ⟪MemLp.toLp _ hmem, MemLp.toLp _ hmem⟫_ℂ =
      ((∫ x, ‖(1 : ℂ) - baezDuarteApproximant N x‖ ^ 2 ∂unitScaleMeasure : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hmem] with x hx
    rw [hx, RCLike.inner_apply', RCLike.conj_mul, Complex.ofReal_pow]
    rfl
  rw [h2] at h1
  have h3 : ((‖MemLp.toLp _ hmem‖ ^ 2 : ℝ) : ℂ) =
      ((∫ x, ‖(1 : ℂ) - baezDuarteApproximant N x‖ ^ 2 ∂unitScaleMeasure : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact h1
  exact Complex.ofReal_injective h3

/-- The Báez-Duarte estimate puts the constant section in the closed span of the
integer subfamily. -/
theorem exactScaleClosureNat_of_baezDuarteEstimate (h : BaezDuarteEstimate) :
    ExactScaleClosureNat := by
  unfold ExactScaleClosureNat
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  refine mem_closure_of_tendsto (b := atTop) (f := fun N : ℕ =>
    MemLp.toLp (baezDuarteApproximant N) (baezDuarteApproximant_memLp N)) ?_
    (Filter.Eventually.of_forall fun N => baezDuarteApproximant_toLp_mem_span N)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h' : Tendsto (fun N : ℕ => ‖constantSection -
      MemLp.toLp (baezDuarteApproximant N) (baezDuarteApproximant_memLp N)‖ ^ 2) atTop (𝓝 0) :=
    h.congr fun N => (norm_constantSection_sub_toLp_sq N).symm
  have h'' : Tendsto (fun N : ℕ => ‖constantSection -
      MemLp.toLp (baezDuarteApproximant N) (baezDuarteApproximant_memLp N)‖) atTop (𝓝 0) := by
    have := h'.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  refine h''.congr fun N => ?_
  rw [norm_sub_rev]

/-- The Báez-Duarte estimate implies the Riemann Hypothesis. -/
theorem riemannHypothesis_of_baezDuarteEstimate (h : BaezDuarteEstimate) : RiemannHypothesis :=
  riemannHypothesis_of_exactScaleClosureNat (exactScaleClosureNat_of_baezDuarteEstimate h)

/-- Under RH, the critical-line estimate implies the Riemann Hypothesis' own
Báez-Duarte form of closure: the chain `RH ∧ line estimate ⟹ BD ⟹ closure ⟹ RH`. -/
theorem riemannHypothesis_of_rh_of_line (hRH : RiemannHypothesis) (hline : BaezDuarteLineEstimate) :
    ExactScaleClosureNat :=
  exactScaleClosureNat_of_baezDuarteEstimate (baezDuarteEstimate_of_rh_of_line hRH hline)

end CompactDualSpectrum

end

#print axioms CompactDualSpectrum.baezDuarteApproximant_toLp_mem_span
#print axioms CompactDualSpectrum.exactScaleClosureNat_of_baezDuarteEstimate
#print axioms CompactDualSpectrum.riemannHypothesis_of_baezDuarteEstimate
#print axioms CompactDualSpectrum.riemannHypothesis_of_rh_of_line
