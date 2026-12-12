import ManuscriptDyadicRate

noncomputable section
open Filter Finset MeasureTheory CompactDualHeight
open scoped Topology
namespace CompactDualSpectrum.FloorIteration

private abbrev P := splitWindow manuscriptWindow
private abbrev D := ∫ y in Set.Ioi 0, manuscriptWindow y

/-- Centered count at the integer square, in units of its square root. -/
def manuscriptSquareCountError (n : ℕ) : ℝ :=
  (P ((n:ℝ)^2) - D*(n:ℝ)^2)/n

/-- The two dyadic steps together have square endpoints and remove the intermediate count. -/
def manuscriptSquareDyadicDifference (n : ℕ) : ℝ :=
  (4*P ((n:ℝ)^2) - P (((2*n:ℕ):ℝ)^2))/(2*n)

theorem manuscriptSquareDyadicDifference_eq {n : ℕ} (hn : 0 < n) :
    manuscriptSquareDyadicDifference n =
      2*manuscriptSquareCountError n - manuscriptSquareCountError (2*n) := by
  unfold manuscriptSquareDyadicDifference manuscriptSquareCountError
  push_cast
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']
  ring

/-- At each starting integer the prime-density limit removes the endpoint of the ladder. -/
theorem manuscriptSquareCountError_terminal {n : ℕ} (hn : 0 < n) :
    Tendsto (fun j : ℕ ↦ manuscriptSquareCountError (2^j*n) / (2:ℝ)^j) atTop (𝓝 0) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hg : Tendsto (fun j : ℕ ↦ (2:ℝ)^j*n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hn'
  have hg2 := ((tendsto_pow_atTop_iff (α := ℝ) (n := 2)).2 (by decide)).comp hg
  have h := ((tendsto_manuscript_splitWindow_div.comp hg2).sub_const D).mul_const (n:ℝ)
  rw [sub_self,zero_mul] at h
  apply h.congr
  intro j
  change (P (((2:ℝ)^j*n)^2)/(((2:ℝ)^j*n)^2) - D)*n = _
  unfold manuscriptSquareCountError
  push_cast
  field_simp [hn'.ne']

/-- Exact partial sum including the still-unfolded last count. -/
theorem manuscriptSquareCountError_telescope {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (∑ j ∈ range m, manuscriptSquareDyadicDifference (2^j*n)/(2:ℝ)^(j+1)) +
        manuscriptSquareCountError (2^m*n)/(2:ℝ)^m = manuscriptSquareCountError n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    rw [manuscriptSquareDyadicDifference_eq (by positivity : 0 < 2^m*n)]
    rw [show 2*(2^m*n) = 2^(m+1)*n by ring]
    field_simp
    ring

theorem tendsto_manuscriptSquareDyadicSum {n : ℕ} (hn : 0 < n) :
    Tendsto (fun m : ℕ ↦ ∑ j ∈ range m, manuscriptSquareDyadicDifference (2^j*n)/(2:ℝ)^(j+1))
      atTop (𝓝 (manuscriptSquareCountError n)) := by
  have h := (tendsto_const_nhds (x := manuscriptSquareCountError n)).sub
    (manuscriptSquareCountError_terminal hn)
  rw [sub_zero] at h
  exact h.congr fun m ↦ by linarith only [manuscriptSquareCountError_telescope hn m]

/-- A single bound on the paired differences propagates with the same constant to every
centered square count on the entire tail. -/
theorem manuscriptSquareCountError_of_dyadicDifference {N : ℕ} {C : ℝ}
    (hC : ∀ k ≥ N, |manuscriptSquareDyadicDifference k| ≤ C)
    {n : ℕ} (hn : 0 < n) (hN : N ≤ n) : |manuscriptSquareCountError n| ≤ C := by
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left (C/2)
  have h := (tendsto_manuscriptSquareDyadicSum hn).abs
  apply le_of_tendsto_of_tendsto' h (g := fun m : ℕ ↦ ∑ j ∈ range m, (C/2)*(1/2:ℝ)^j)
      (by simpa only [show (C/2)*(1-(1/2:ℝ))⁻¹ = C by ring] using hgeom.tendsto_sum_nat)
  intro m
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro j _
  have hnj : n ≤ 2^j*n := Nat.le_mul_of_pos_left n (by positivity)
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^(j+1))]
  calc
    _ ≤ C / (2:ℝ)^(j+1) := div_le_div_of_nonneg_right (hC _ (hN.trans hnj)) (by positivity)
    _ = _ := by rw [pow_succ,one_div_pow]; ring

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscriptSquareDyadicDifference_eq
#print axioms CompactDualSpectrum.FloorIteration.manuscriptSquareCountError_terminal
#print axioms CompactDualSpectrum.FloorIteration.manuscriptSquareCountError_telescope
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptSquareDyadicSum
#print axioms CompactDualSpectrum.FloorIteration.manuscriptSquareCountError_of_dyadicDifference
