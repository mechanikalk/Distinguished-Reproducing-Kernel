import PrimeKummerDegree
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Growth of a dyadic cost bound

For inputs of bit length L, write h = floor(log₂ L). A bound of C · 54^h
has ratio at most C · (54/64)^h to L^6. These implications apply to any
specified count satisfying the hypothesis.
-/

namespace CompactDualSpectrum

open Filter

private theorem kummerLog_tendsto : Tendsto Nat.log2 atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ⟨2 ^ b, fun n hn => ?_⟩
  exact (Nat.le_log2 ((Nat.two_pow_pos b).trans_le hn).ne').mpr hn

/-- A bound with exponent 35/6 expressed entirely in natural numbers. -/
theorem kummer_power35 (f : ℕ → ℕ) (C : ℕ)
    (hf : ∀ n, 32 ≤ aksBits n → f n ≤ C * 54 ^ (aksBits n).log2)
    (n : ℕ) (hn : 32 ≤ aksBits n) :
    f n ^ 6 ≤ C ^ 6 * (aksBits n) ^ 35 := by
  let h := (aksBits n).log2
  have hL : 2 ^ h ≤ aksBits n := Nat.log2_self_le (by omega)
  have hpow : (54 ^ h) ^ 6 ≤ (aksBits n) ^ 35 := by
    calc
      (54 ^ h) ^ 6 = (54 ^ 6) ^ h := by rw [← pow_mul, ← pow_mul, Nat.mul_comm h]
      _ ≤ (2 ^ 35) ^ h := Nat.pow_le_pow_left (by decide) _
      _ = (2 ^ h) ^ 35 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 35]
      _ ≤ (aksBits n) ^ 35 := Nat.pow_le_pow_left hL _
  refine (Nat.pow_le_pow_left (hf n hn) 6).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ hpow

/-- The specified count divided by the sixth power of input length tends to zero. -/
theorem kummer_subsix (f : ℕ → ℕ) (C : ℕ)
    (hf : ∀ n, 32 ≤ aksBits n → f n ≤ C * 54 ^ (aksBits n).log2) :
    Tendsto (fun n : ℕ => (f n : ℝ) / (aksBits n : ℝ) ^ 6) atTop (nhds 0) := by
  have hbits : Tendsto aksBits atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) kummerLog_tendsto
  have hh : Tendsto (fun n => (aksBits n).log2) atTop atTop := kummerLog_tendsto.comp hbits
  have hg : Tendsto (fun n => (C : ℝ) * (54 / 64 : ℝ) ^ (aksBits n).log2) atTop (nhds 0) := by
    have hratio := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 54 / 64) (by norm_num : (54 / 64 : ℝ) < 1)
    simpa only [Function.comp_def, mul_zero] using (hratio.comp hh).const_mul (C : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [hbits.eventually (eventually_ge_atTop 32)] with n hn
  have hL : 2 ^ (aksBits n).log2 ≤ aksBits n := Nat.log2_self_le (by omega)
  have hw : 64 ^ (aksBits n).log2 ≤ aksBits n ^ 6 := by
    convert Nat.pow_le_pow_left hL 6 using 1
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    rfl
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div₀ (by positivity) (by exact_mod_cast hf n hn) (by positivity)
    (by exact_mod_cast hw)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.kummer_power35
#print axioms CompactDualSpectrum.kummer_subsix
