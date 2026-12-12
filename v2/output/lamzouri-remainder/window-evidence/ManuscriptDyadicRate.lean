import ManuscriptSplitDensity
import SignedSplitScaleAverage
import DyadicSignedRecursion

open Filter Finset MeasureTheory CompactDualHeight
open scoped Topology

noncomputable section
namespace CompactDualSpectrum.FloorIteration

private theorem adjacent_split_counts (W : ℝ → ℝ)
    (hs : Function.support W ⊆ Set.Ioc (1/2) 2) {x : ℝ} (hx : 0 < x) :
    splitDifference W x = 2 * splitWindow W x - splitWindow W (2*x) := by
  rw [splitWindow_eq_of_cutoff W hs hx (show 2*x ≤ 4*x by linarith),
    splitWindow_eq_of_cutoff W hs (show 0 < 2*x by positivity) (show 2*(2*x) ≤ 4*x by linarith)]
  rfl

private theorem count_error_of_signed_rate {P S : ℝ → ℝ} {D C : ℝ}
    (hD : Tendsto (fun y ↦ P y/y) atTop (𝓝 D))
    (hS : ∀ y, 4 ≤ y → S y = 2*P y - P (2*y))
    (hC : ∀ y, 4 ≤ y → |S y| ≤ C * Real.sqrt y)
    {x : ℝ} (hx : 4 ≤ x) :
    |P x-D*x| ≤ (C/(2-Real.sqrt 2))*Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  let F := fun j : ℕ ↦ P (2^j*x)/(2^j) - D*x
  let q := Real.sqrt 2 / 2
  have hroot := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hden : 0 < 2 - Real.sqrt 2 := by nlinarith
  have hq : q < 1 := by dsimp [q]; linarith
  have hdyad : Tendsto (fun j : ℕ ↦ (2:ℝ)^j*x) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hx0
  have hFlim : Tendsto F atTop (𝓝 0) := by
    have he : F = fun j : ℕ ↦ (P (2^j*x)/(2^j*x)-D)*x := by
      funext j
      dsimp only [F]
      field_simp
    rw [he]
    simpa [Function.comp_def] using (((hD.comp hdyad).sub_const D).mul_const x)
  have hstep (j : ℕ) : |F j| - |F (j+1)| ≤ (C*Real.sqrt x/2) * q^j := by
    have hY : 4 ≤ (2:ℝ)^j*x :=
      hx.trans (le_mul_of_one_le_left hx0.le (one_le_pow₀ (by norm_num)))
    have e : F j - F (j+1) = S (2^j*x)/(2*2^j) := by
      dsimp only [F]
      rw [hS _ hY,pow_succ]
      rw [show 2*((2:ℝ)^j*x) = 2^j*2*x by ring]
      field_simp
      ring
    have hf : |F j| ≤ |F j-F (j+1)| + |F (j+1)| := by
      simpa only [sub_zero] using abs_sub_le (F j) (F (j+1)) 0
    have hp (n : ℕ) : Real.sqrt ((2:ℝ)^n) = (Real.sqrt 2)^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
    have hrate : |F j - F (j+1)| ≤ (C*Real.sqrt x/2) * q^j := by
      rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*2^j)]
      calc
        _ ≤ (C*Real.sqrt (2^j*x))/(2*2^j) :=
          div_le_div_of_nonneg_right (hC _ hY) (by positivity)
        _ = _ := by rw [Real.sqrt_mul (by positivity), hp]; dsimp only [q]; rw [div_pow]; ring
    linarith
  have H := one_sided_recursion_from_limit (fun j ↦ |F j|)
    (fun j ↦ |F j|-|F (j+1)|) (I := 0) (C := C*Real.sqrt x/2) (q := q)
    (by simpa using hFlim.abs) (by dsimp [q]; positivity) hq (fun _ ↦ rfl) hstep
  have hed : C*Real.sqrt x/2/(1-q) = C/(2-Real.sqrt 2)*Real.sqrt x := by
    dsimp only [q]
    rw [div_div,show 2*(1-Real.sqrt 2/2) = 2-Real.sqrt 2 by ring]
    ring
  simpa [F,hed] using H

private theorem signed_rate_of_count_error {P S : ℝ → ℝ} {D C : ℝ}
    (hS : ∀ y, 4 ≤ y → S y = 2*P y - P (2*y))
    (hC : ∀ y, 4 ≤ y → |P y-D*y| ≤ C * Real.sqrt y)
    {x : ℝ} (hx : 4 ≤ x) :
    |S x| ≤ ((2+Real.sqrt 2)*C)*Real.sqrt x := by
  have he : S x = 2*(P x-D*x) - (P (2*x)-D*(2*x)) := by rw [hS _ hx]; ring
  rw [he]
  calc
    _ ≤ |2*(P x-D*x)| + |P (2*x)-D*(2*x)| := abs_sub ..
    _ ≤ 2*(C*Real.sqrt x) + C*Real.sqrt (2*x) := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hC x hx) (by norm_num)) (hC (2*x) (by linarith))
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; ring

/-- The ordinary limit of the signed partial sums on the infinite dyadic
ladder recovers the centered count at its starting scale. -/
theorem manuscript_dyadic_series_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun m : ℕ ↦ ∑ j ∈ range m, splitDifference manuscriptWindow (2^j*x)/(2^j*x))
      atTop (𝓝 (2*(splitWindow manuscriptWindow x/x - ∫ y in Set.Ioi 0, manuscriptWindow y))) := by
  simp_rw [split_dyadic_telescope manuscriptWindow manuscriptWindow_support hx]
  have hdyad : Tendsto (fun j : ℕ ↦ (2:ℝ)^j*x) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hx
  exact (tendsto_const_nhds.sub (tendsto_manuscript_splitWindow_div.comp hdyad)).const_mul 2

/-- For the manuscript packet the signed error at adjacent scales obeys a
uniform square-root bound exactly when the unsigned count approximates its
true density times x to square-root accuracy. -/
theorem manuscript_signed_sqrt_iff_count_discrepancy :
    (∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → |splitDifference manuscriptWindow x| ≤ C * Real.sqrt x) ↔
    ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x →
      |splitWindow manuscriptWindow x - (∫ y in Set.Ioi 0, manuscriptWindow y)*x| ≤ C * Real.sqrt x := by
  have he (x : ℝ) (hx : 4 ≤ x) := adjacent_split_counts manuscriptWindow manuscriptWindow_support
    (show 0 < x by linarith)
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C/(2-Real.sqrt 2), fun _ hx ↦ count_error_of_signed_rate
      tendsto_manuscript_splitWindow_div he hC hx⟩
  · rintro ⟨C,hC⟩
    exact ⟨(2+Real.sqrt 2)*C, fun _ hx ↦ signed_rate_of_count_error he hC hx⟩

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_dyadic_series_limit
#print axioms CompactDualSpectrum.FloorIteration.manuscript_signed_sqrt_iff_count_discrepancy
