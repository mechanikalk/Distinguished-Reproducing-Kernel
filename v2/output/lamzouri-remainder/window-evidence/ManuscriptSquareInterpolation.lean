import ManuscriptCompactUniformity

noncomputable section
open Set Filter MeasureTheory CompactDualHeight
namespace CompactDualSpectrum.FloorIteration

private theorem preceding_square {x : ℝ} (hx : 4 ≤ x) :
    ∃ n : ℕ, 2 ≤ n ∧ (n:ℝ) ≤ Real.sqrt x ∧ (n:ℝ)^2 ≤ x ∧
      x ≤ 4*(n:ℝ)^2 ∧ x-(n:ℝ)^2 ≤ 3*Real.sqrt x := by
  let n := ⌊Real.sqrt x⌋₊
  have hroot : 2 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hn : 2 ≤ n := Nat.le_floor (by simpa using hroot)
  have hnr : (n:ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hnext : Real.sqrt x < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hnreal : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hsqr := Real.sq_sqrt (by linarith : 0 ≤ x)
  have hlo : (n:ℝ)^2 ≤ x := by nlinarith [sq_le_sq' (by linarith : -Real.sqrt x ≤ (n:ℝ)) hnr]
  have hu : x < ((n:ℝ)+1)^2 := by nlinarith [mul_self_lt_mul_self (Real.sqrt_nonneg x) hnext]
  refine ⟨n,hn,hnr,hlo,?_,by nlinarith⟩
  have h := mul_self_lt_mul_self (by linarith : 0 ≤ (n:ℝ)+1) (show (n:ℝ)+1 < 2*n by linarith)
  nlinarith

/-- A bound on all sufficiently large integer samples extends over the finitely
many earlier squares by increasing the constant once. -/
private theorem include_initial_squares (E : ℕ → ℝ) {C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, |E n| ≤ C*n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 2 ≤ n → |E n| ≤ B*n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let M := ∑ n ∈ Finset.range N, |E n|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let B := max M |C|
  have hB : 0 ≤ B := hM.trans (le_max_left ..)
  refine ⟨B,hB,fun n hn ↦ ?_⟩
  by_cases hlarge : N ≤ n
  · exact (hN n hlarge).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_max_right ..)) (Nat.cast_nonneg _))
  · have he : |E n| ≤ M := Finset.single_le_sum (f := fun j ↦ |E j|)
      (fun j _ ↦ abs_nonneg (E j)) (Finset.mem_range.mpr (lt_of_not_ge hlarge))
    have hone : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact he.trans ((le_max_left M |C|).trans (le_mul_of_one_le_right hB hone))

/-- The centered, unsigned count has square-root discrepancy on all real
scales from four onwards exactly when its eventual integer-square samples do. -/
theorem manuscript_centered_square_count_iff_all :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |splitWindow manuscriptWindow ((n:ℝ)^2) -
      (∫ y in Ioi 0, manuscriptWindow y)*(n:ℝ)^2| ≤ C*n) ↔
    ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → |splitWindow manuscriptWindow x -
      (∫ y in Ioi 0, manuscriptWindow y)*x| ≤ C*Real.sqrt x := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨B,hB,hbound⟩ := include_initial_squares (fun n : ℕ ↦ manuscriptPrimeError ((n:ℝ)^2)) hC
    obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
      (compact_of_support_interval (manuscriptWindow_support.trans Ioc_subset_Icc_self))
      manuscriptWindow_contDiff (by simp)
    let D := ∫ y in Ioi 0, manuscriptWindow y
    let K : ℝ := 32*Real.log 4*L + |D|
    have hK : 0 ≤ K := by dsimp [K]; positivity
    refine ⟨B+3*K,fun x hx ↦ ?_⟩
    obtain ⟨n,hn,hnr,hlo,hup,hgap⟩ := preceding_square hx
    have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hdiff := splitWindow_local_lipschitz hL manuscriptWindow_support
      (pow_pos hnpos 2) hlo hup
    have hstep : |manuscriptPrimeError x-manuscriptPrimeError ((n:ℝ)^2)| ≤ K*(x-(n:ℝ)^2) := by
      rw [show manuscriptPrimeError x - manuscriptPrimeError ((n:ℝ)^2) =
          (splitWindow manuscriptWindow x - splitWindow manuscriptWindow ((n:ℝ)^2)) - D*(x-(n:ℝ)^2) by
        dsimp [manuscriptPrimeError,D]; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hlo)]
      dsimp only [K]
      linarith
    change |manuscriptPrimeError x| ≤ _
    calc
      _ ≤ |manuscriptPrimeError x-manuscriptPrimeError ((n:ℝ)^2)| + |manuscriptPrimeError ((n:ℝ)^2)| := by
        simpa using abs_sub_le (manuscriptPrimeError x) (manuscriptPrimeError ((n:ℝ)^2)) 0
      _ ≤ K*(3*Real.sqrt x) + B*Real.sqrt x := add_le_add
        (hstep.trans (mul_le_mul_of_nonneg_left hgap hK))
        ((hbound n hn).trans (mul_le_mul_of_nonneg_left hnr hB))
      _ = _ := by ring
  · rintro ⟨C,hC⟩
    refine ⟨C,?_⟩
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hs : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-2)]
    simpa only [Real.sqrt_sq (Nat.cast_nonneg n)] using hC _ hs

/-- The requested uniform bound for the finite compact Fourier sum on
integer squares is equivalent to a square-root error for the centered
unsigned ordinary split-prime count on those very squares. -/
theorem manuscript_square_F_iff_centered_square_count :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ‖manuscriptCompactPrimeSum ((n:ℝ)^2)‖ ≤ C) ↔
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |splitWindow manuscriptWindow ((n:ℝ)^2) -
      (∫ y in Ioi 0, manuscriptWindow y)*(n:ℝ)^2| ≤ C*n :=
  manuscript_compact_uniform_iff_square_tail.symm.trans
    (manuscriptCompactPrimeSum_iff_count_discrepancy.trans manuscript_centered_square_count_iff_all.symm)

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_centered_square_count_iff_all
#print axioms CompactDualSpectrum.FloorIteration.manuscript_square_F_iff_centered_square_count
