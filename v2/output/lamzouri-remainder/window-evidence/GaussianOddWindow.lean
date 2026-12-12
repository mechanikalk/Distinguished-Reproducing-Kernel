import GaussianEvenPrimePowers
import RamifiedPrimeRecursion
import FloorIteration

noncomputable section
open Set
namespace CompactDualSpectrum.FloorIteration

/-- Retain the odd norms of the Gaussian prime-power sum. -/
def oddPrimeWindow (W : ℝ → ℂ) (x : ℝ) : ℂ :=
  normWindowSum (fun n ↦ if Even n then 0 else (gaussianMangoldt n : ℂ)) W x

/-- The complementary even-norm sum consists exactly of the ramified ladder. -/
theorem gaussian_window_eq_odd_add_ramified {W : ℝ → ℂ} {a b x : ℝ}
    (hsupp : Function.support W ⊆ Icc a b) (hx : 0 < x) :
    normWindowSum (fun n ↦ (gaussianMangoldt n : ℂ)) W x =
      oddPrimeWindow W x + ramifiedWindow W x := by
  let oddC := fun n : ℕ ↦ if Even n then (0 : ℂ) else (gaussianMangoldt n : ℂ)
  let evenC := fun n : ℕ ↦ if Even n then (gaussianMangoldt n : ℂ) else 0
  let f := fun n : ℕ ↦ evenC n * W (n / x)
  have hrange : Function.support f ⊆ Set.range (fun j : ℕ ↦ (2 : ℕ)^(j+1)) := by
    intro n hn
    change evenC n * W (n / x) ≠ 0 at hn
    have hc := left_ne_zero_of_mul hn
    by_cases he : Even n
    · obtain ⟨j, hj⟩ := (gaussianMangoldt_even_ne_zero_iff he).mp
        (by simpa [evenC, he] using hc)
      exact ⟨j, hj.symm⟩
    · simp [evenC, he] at hc
  have hinj : Function.Injective (fun j : ℕ ↦ (2 : ℕ)^(j+1)) :=
    fun _ _ he ↦ Nat.succ_inj.mp (Nat.pow_right_injective (by decide : 2 ≤ 2) he)
  have heven : (∑' n : ℕ, f n) = ramifiedWindow W x := by
    rw [← hinj.tsum_eq hrange]
    apply tsum_congr
    intro j
    have he : Even (2^(j+1) : ℕ) := (by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)
    simp [f, evenC, he, gaussianMangoldt_two_pow_succ]
  change (∑' n : ℕ, (gaussianMangoldt n : ℂ) * W (n / x)) =
    (∑' n : ℕ, oddC n * W (n / x)) + ramifiedWindow W x
  rw [← heven, ← (normWindowSummable hx oddC hsupp).tsum_add (normWindowSummable hx evenC hsupp)]
  apply tsum_congr
  intro n
  by_cases he : Even n <;> simp [oddC, evenC, he]

/-- Beyond the ramified boundary atom, one doubling leaves exactly the odd
prime-power difference and one copy of the ramified window. -/
theorem gaussian_difference_eq_odd_add_ramified {W : ℝ → ℂ} {x : ℝ}
    (hsupp : Function.support W ⊆ Icc (1/2) 2) (hx : 2 < x) :
    gaussianDifference W x = 2 * oddPrimeWindow W x - oddPrimeWindow W (2*x) +
      ramifiedWindow W x := by
  have hxpos : 0 < x := by linarith
  have hcut : W (1/x) = 0 := by
    by_contra hn
    exact (not_le_of_gt ((div_lt_iff₀ hxpos).mpr (by linarith) : 1/x < 1/2)) (hsupp hn).1
  dsimp only [gaussianDifference]
  rw [gaussian_window_eq_odd_add_ramified hsupp hxpos,
    gaussian_window_eq_odd_add_ramified hsupp (by positivity : 0 < 2*x),
    ramifiedWindow_double hsupp hxpos, hcut]
  ring

/-- At every dyadic iterate the contribution to the signed difference from
all even norms is the same value at the starting scale. -/
theorem gaussian_difference_at_every_doubling {W : ℝ → ℂ} {x : ℝ}
    (hsupp : Function.support W ⊆ Icc (1/2) 2) (hx : 2 < x) (k : ℕ) :
    let y := (2 : ℝ)^k*x
    gaussianDifference W y = 2 * oddPrimeWindow W y - oddPrimeWindow W (2*y) +
      ramifiedWindow W x := by
  have hp : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have hy : 2 < (2 : ℝ)^k*x := hx.trans_le (le_mul_of_one_le_left (by linarith) hp)
  exact (gaussian_difference_eq_odd_add_ramified hsupp hy).trans
    (by rw [ramifiedWindow_pow_two_mul hsupp hx k])

/-- Removing every even norm changes the signed Gaussian difference by a
uniformly bounded amount at all positive scales, including the boundary atom. -/
theorem gaussian_sub_odd_difference_norm_le {W : ℝ → ℂ} {B x : ℝ}
    (hsupp : Function.support W ⊆ Icc (1/2) 2) (hW : ∀ t, ‖W t‖ ≤ B) (hx : 0 < x) :
    ‖gaussianDifference W x - (2 * oddPrimeWindow W x - oddPrimeWindow W (2*x))‖
      ≤ 4 * B * Real.log 2 := by
  calc
    _ = ‖2 * ramifiedWindow W x - ramifiedWindow W (2*x)‖ := by
      dsimp only [gaussianDifference]
      rw [gaussian_window_eq_odd_add_ramified hsupp hx,
        gaussian_window_eq_odd_add_ramified hsupp (by positivity : 0 < 2*x)]
      congr 1
      ring
    _ ≤ _ := ramifiedDifference_norm_le_four hsupp hW hx

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.gaussian_window_eq_odd_add_ramified
#print axioms CompactDualSpectrum.FloorIteration.gaussian_difference_eq_odd_add_ramified
#print axioms CompactDualSpectrum.FloorIteration.gaussian_difference_at_every_doubling
#print axioms CompactDualSpectrum.FloorIteration.gaussian_sub_odd_difference_norm_le
