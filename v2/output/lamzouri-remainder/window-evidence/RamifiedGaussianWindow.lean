import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction zeta Moebius

namespace CompactDualSpectrum

/-- Real mod-four character as an arithmetic function on positive integers. -/
def gaussianCharCoeff : ArithmeticFunction ℝ :=
  ⟨fun n ↦ (ZMod.χ₄ n : ℝ), by norm_num [ZMod.χ₄_nat_eq_if_mod_four]⟩

private theorem gaussianCharCoeff_mul (a b : ℕ) :
    gaussianCharCoeff (a*b) = gaussianCharCoeff a * gaussianCharCoeff b := by
  change ((ZMod.χ₄ ((a*b : ℕ) : ZMod 4) : ℤ) : ℝ) = _
  rw [Nat.cast_mul, map_mul, Int.cast_mul]
  rfl

/-- Coefficients of ζ(s)L(s,χ₄), indexed by absolute norm. -/
def gaussianIdealCoeff : ArithmeticFunction ℝ :=
  (ζ : ArithmeticFunction ℝ) * gaussianCharCoeff

/-- The inverse coefficients factor into ordinary and character-twisted Möbius. -/
def gaussianInverseCoeff : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ) * gaussianCharCoeff.pmul (μ : ArithmeticFunction ℝ)

private theorem gaussianCharCoeff_twist_mul (f g : ArithmeticFunction ℝ) :
    gaussianCharCoeff.pmul (f*g) = (gaussianCharCoeff.pmul f) * (gaussianCharCoeff.pmul g) := by
  ext n
  simp only [pmul_apply, mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hu).1
  rw [←he, gaussianCharCoeff_mul]
  ring

private theorem gaussianCharCoeff_twist_one :
    gaussianCharCoeff.pmul 1 = 1 := by
  ext n
  rcases eq_or_ne n 1 with rfl | hn
  · norm_num [pmul_apply, gaussianCharCoeff, ZMod.χ₄_nat_eq_if_mod_four]
  · simp [pmul_apply, one_apply_ne hn]

/-- The correction by the unlogged lattice packet becomes exactly the unit
coefficient under Gaussian Möbius inversion. -/
theorem gaussianInverseCoeff_mul_idealCoeff :
    gaussianInverseCoeff * gaussianIdealCoeff = 1 := by
  unfold gaussianInverseCoeff gaussianIdealCoeff
  calc
    _ = ((μ : ArithmeticFunction ℝ) * ζ) *
        ((gaussianCharCoeff.pmul (μ : ArithmeticFunction ℝ)) *
          (gaussianCharCoeff.pmul (ζ : ArithmeticFunction ℝ))) := by
            rw [pmul_zeta]; ring
    _ = 1 := by rw [←gaussianCharCoeff_twist_mul, coe_moebius_mul_coe_zeta,
      gaussianCharCoeff_twist_one, one_mul]

private theorem log_weight_convolution (f g : ArithmeticFunction ℝ) :
    ArithmeticFunction.log.pmul (f*g) =
      (ArithmeticFunction.log.pmul f)*g + f*(ArithmeticFunction.log.pmul g) := by
  ext n
  simp only [pmul_apply, log_apply, ArithmeticFunction.mul_apply, add_apply,
    Finset.mul_sum, ←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro u hu
  obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hu
  have hu₁ := left_ne_zero_of_mul (he ▸ hn)
  have hu₂ := right_ne_zero_of_mul (he ▸ hn)
  rw [← he, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hu₁) (Nat.cast_ne_zero.mpr hu₂)]
  ring

/-- Inversion of the logged ideal count gives exactly the Gaussian
von Mangoldt coefficient, including the ramified prime. -/
theorem gaussianInverseCoeff_mul_logged_ideal (n : ℕ) :
    (gaussianInverseCoeff * ArithmeticFunction.log.pmul gaussianIdealCoeff) n =
      (1 + (ZMod.χ₄ n : ℝ)) * ArithmeticFunction.vonMangoldt n := by
  have hc : (gaussianCharCoeff.pmul ArithmeticFunction.vonMangoldt) * gaussianCharCoeff =
      ArithmeticFunction.log.pmul gaussianCharCoeff := by
    calc
      _ = (gaussianCharCoeff.pmul ArithmeticFunction.vonMangoldt) *
          (gaussianCharCoeff.pmul (ζ : ArithmeticFunction ℝ)) := by rw [pmul_zeta]
      _ = _ := by rw [← gaussianCharCoeff_twist_mul, vonMangoldt_mul_zeta, pmul_comm]
  have hlog : ArithmeticFunction.log.pmul gaussianIdealCoeff =
      gaussianIdealCoeff * (ArithmeticFunction.vonMangoldt +
        gaussianCharCoeff.pmul ArithmeticFunction.vonMangoldt) := by
    rw [gaussianIdealCoeff, log_weight_convolution, pmul_zeta, ←hc,
      ←vonMangoldt_mul_zeta]
    ring
  rw [hlog, ←mul_assoc, gaussianInverseCoeff_mul_idealCoeff, one_mul, add_apply, pmul_apply]
  change _ = (1 + gaussianCharCoeff n) * ArithmeticFunction.vonMangoldt n
  ring

/-- Each odd divisor of 2n already divides n, and χ₄ vanishes on
even divisors. This is the ideal-norm version of ramification at 2. -/
theorem gaussianIdealCoeff_double (n : ℕ) : gaussianIdealCoeff (2*n) = gaussianIdealCoeff n := by
  by_cases hn : n = 0
  · simp [hn]
  simp only [gaussianIdealCoeff, coe_zeta_mul_apply]
  symm
  apply Finset.sum_subset
  · intro d hd
    apply Nat.mem_divisors.mpr
    exact ⟨dvd_mul_of_dvd_right (Nat.mem_divisors.mp hd).1 2, mul_ne_zero (by decide) hn⟩
  · intro d hd hdn
    have he : d % 2 = 0 := by
      by_contra he
      have hodd : Odd d := Nat.odd_iff.mpr (by omega)
      have hdiv := hodd.coprime_two_right.dvd_of_dvd_mul_left (Nat.mem_divisors.mp hd).1
      exact hdn (Nat.mem_divisors.mpr ⟨hdiv, hn⟩)
    change (ZMod.χ₄ d : ℝ) = 0
    rw [ZMod.χ₄_nat_eq_if_mod_four, if_pos he, Int.cast_zero]

/-- After moving all packets to the common scale 2x, the corrected dyadic
logarithmic coefficient is exactly the even-minus-odd parity character. -/
theorem gaussian_ramified_parity_log (n : ℕ) (hn : n ≠ 0) :
    2 * (if Even n then gaussianIdealCoeff (n/2) *
          (Real.log (n/2 : ℕ) + Real.log 2) else 0) -
        gaussianIdealCoeff n * Real.log n =
      (if Even n then (1 : ℝ) else -1) * gaussianIdealCoeff n * Real.log n := by
  by_cases he : Even n
  · have hre : 2 * (n/2) = n := Nat.mul_div_cancel' he.two_dvd
    have hhalf : n/2 ≠ 0 := by omega
    have hlog : Real.log n = Real.log 2 + Real.log (n / 2 : ℕ) := by
      conv_lhs => rw [← hre, Nat.cast_mul, Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hhalf)]
      norm_num
    have hcoeff : gaussianIdealCoeff n = gaussianIdealCoeff (n/2) := by
      simpa only [hre] using gaussianIdealCoeff_double (n/2)
    rw [if_pos he, if_pos he, hcoeff, hlog]
    ring
  · simp [he]

/-- Every Gaussian integer of even coordinate sum is uniquely divisible
by 1+i. Multiplication by it in coordinates is (a-b,a+b). -/
def gaussianParityEquiv : (ℤ × ℤ) ≃ {v : ℤ × ℤ // (v.1+v.2)%2 = 0} where
  toFun z := ⟨(z.1-z.2,z.1+z.2), by dsimp; omega⟩
  invFun z := ((z.val.1+z.val.2)/2,(z.val.2-z.val.1)/2)
  left_inv := by rintro ⟨a,b⟩; apply Prod.ext <;> dsimp <;> omega
  right_inv := by rintro ⟨⟨a,b⟩,h⟩; apply Subtype.ext; apply Prod.ext <;> dsimp at * <;> omega

theorem gaussianParityEquiv_norm (z : ℤ × ℤ) :
    (gaussianParityEquiv z).val.1^2+(gaussianParityEquiv z).val.2^2 = 2*(z.1^2+z.2^2) := by
  change (z.1-z.2)^2+(z.1+z.2)^2 = _
  ring

/-- Dirichlet atom at the norm of the ramified Gaussian prime. -/
def ramifiedAtom (c : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 2 then c else 0, by norm_num⟩

private theorem ramifiedAtom_mul_apply (c : ℝ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    (ramifiedAtom c * f) n = if Even n then c * f (n / 2) else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun i j ↦ ramifiedAtom c i * f j)]
  change (∑ i ∈ n.divisors, (if i = 2 then c else 0) * f (n / i)) = _
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  by_cases he : Even n
  · simp [he, Nat.mem_divisors, he.two_dvd, hn]
  · have hd : ¬2 ∣ n := by simpa only [even_iff_two_dvd] using he
    simp [he, hd, Nat.mem_divisors, hn]

/-- Logged lattice coefficients with a sign for the two parity cosets of
the image of multiplication by 1+i. -/
def gaussianParityLog : ArithmeticFunction ℝ :=
  ⟨fun n ↦ (if Even n then 1 else -1) * gaussianIdealCoeff n * Real.log n, by simp⟩

private theorem arithmeticSub_apply (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f - g) n = f n - g n := rfl

private theorem gaussianParityLog_eq :
    gaussianParityLog = (ramifiedAtom 2 - 1) * ArithmeticFunction.log.pmul gaussianIdealCoeff
      + ramifiedAtom (2 * Real.log 2) * gaussianIdealCoeff := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  have h := (gaussian_ramified_parity_log n hn).symm
  rw [sub_mul, one_mul, add_apply, arithmeticSub_apply, ramifiedAtom_mul_apply, ramifiedAtom_mul_apply]
  simp only [pmul_apply, log_apply]
  change (if Even n then (1 : ℝ) else -1) * gaussianIdealCoeff n * Real.log n = _
  refine h.trans ?_
  by_cases he : Even n <;> simp only [he, if_true, if_false] <;> ring

/-- Exact inversion of the signed lattice profile at each integer, with the
only correction supported at norm two. -/
theorem gaussianInverseCoeff_mul_parityLog (n : ℕ) :
    (gaussianInverseCoeff * gaussianParityLog) n =
      (if Even n then 2 * ((1 + (ZMod.χ₄ (n/2 : ℕ) : ℝ)) * vonMangoldt (n/2)) else 0)
        - (1 + (ZMod.χ₄ n : ℝ)) * vonMangoldt n + (if n = 2 then 2 * Real.log 2 else 0) := by
  have h : gaussianInverseCoeff * gaussianParityLog =
      (ramifiedAtom 2 - 1) * (gaussianInverseCoeff * ArithmeticFunction.log.pmul gaussianIdealCoeff)
      + ramifiedAtom (2 * Real.log 2) * (gaussianInverseCoeff * gaussianIdealCoeff) := by
    rw [gaussianParityLog_eq]
    ring
  rw [h, gaussianInverseCoeff_mul_idealCoeff, mul_one, sub_mul, one_mul,
    add_apply, arithmeticSub_apply, ramifiedAtom_mul_apply, gaussianInverseCoeff_mul_logged_ideal,
    gaussianInverseCoeff_mul_logged_ideal]
  rfl

/-- Pair the exact inverse coefficients with any finite window avoiding the
ramified correction. The right side is the adjacent-scale Gaussian prime sum
when the window weights are W(n/(2x)). -/
theorem gaussian_parity_weighted_dyadic (s : Finset ℕ) (W : ℕ → ℝ) (h2 : W 2 = 0) :
    (∑ n ∈ s, (gaussianInverseCoeff * gaussianParityLog) n * W n) =
      ∑ n ∈ s, ((if Even n then
        2 * ((1 + (ZMod.χ₄ (n/2 : ℕ) : ℝ)) * vonMangoldt (n/2)) else 0)
        - (1 + (ZMod.χ₄ n : ℝ)) * vonMangoldt n) * W n := by
  apply sum_congr rfl
  intro n _
  rw [gaussianInverseCoeff_mul_parityLog]
  by_cases hn : n = 2
  · simp [hn, h2]
  · simp [hn]

private theorem sum_doubled_grid (f W : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ range (2*N), (if Even n then 2 * f (n/2) else 0) * W n) =
       2 * ∑ m ∈ range N, f m * W (2*m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1) = (2*N+1)+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih]
    have he : Even (2*N) := even_two_mul N
    have ho : ¬Even (2*N+1) := by rw [Nat.even_iff]; omega
    rw [if_pos he, if_neg ho, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    ring

/-- At a common finite norm cutoff the signed inverse packet equals the
dyadic difference of the actual weighted Gaussian Mangoldt sums. -/
theorem gaussian_parity_weighted_dyadic_range (N : ℕ) (W : ℕ → ℝ) (h2 : W 2 = 0) :
    let c := fun n : ℕ ↦ (1 + (ZMod.χ₄ n : ℝ)) * vonMangoldt n
    (∑ n ∈ range (2*N), (gaussianInverseCoeff * gaussianParityLog) n * W n) =
      2 * (∑ m ∈ range N, c m * W (2*m)) - ∑ n ∈ range (2*N), c n * W n := by
  dsimp only
  rw [gaussian_parity_weighted_dyadic _ W h2]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [sum_doubled_grid (fun n : ℕ ↦ (1 + (ZMod.χ₄ n : ℝ)) * vonMangoldt n) W N]

/-- When the window meets norm two, Möbius inversion leaves the explicit
ramified contribution in the adjacent-scale Gaussian sum. -/
theorem gaussian_parity_weighted_dyadic_range_with_atom (N : ℕ) (hN : 1 < N) (W : ℕ → ℝ) :
    let c := fun n : ℕ ↦ (1 + (ZMod.χ₄ n : ℝ)) * vonMangoldt n
    (∑ n ∈ range (2*N), (gaussianInverseCoeff * gaussianParityLog) n * W n) =
      2 * (∑ m ∈ range N, c m * W (2*m)) - (∑ n ∈ range (2*N), c n * W n) +
        2 * Real.log 2 * W 2 := by
  let c := fun n : ℕ ↦ (1 + (ZMod.χ₄ n : ℝ)) * vonMangoldt n
  have hterms (n : ℕ) : (gaussianInverseCoeff * gaussianParityLog) n * W n =
      ((if Even n then 2 * c (n/2) else 0) * W n - c n * W n) +
      (if n = 2 then 2 * Real.log 2 * W n else 0) := by
    rw [gaussianInverseCoeff_mul_parityLog]
    change (((if Even n then 2*c (n/2) else 0) - c n) +
      (if n = 2 then 2 * Real.log 2 else 0)) * W n = _
    rw [add_mul, sub_mul]
    by_cases heq : n = 2
    · rw [if_pos heq, if_pos heq]
    · rw [if_neg heq, if_neg heq, zero_mul]
  change _ = 2 * (∑ m ∈ range N, c m * W (2*m)) -
    (∑ n ∈ range (2*N), c n * W n) + 2 * Real.log 2 * W 2
  simp_rw [hterms]
  rw [sum_add_distrib, sum_sub_distrib, sum_doubled_grid c W N,
    sum_ite_eq', if_pos (mem_range.mpr (by omega))]

private theorem gaussian_parity_prefix_agrees (N : ℕ) (W : ℕ → ℝ)
    (f : ArithmeticFunction ℝ) (hf : ∀ d, d < 2*N → f d = gaussianInverseCoeff d) :
    (∑ n ∈ range (2*N), (f * gaussianParityLog) n * W n) =
      ∑ n ∈ range (2*N), (gaussianInverseCoeff * gaussianParityLog) n * W n := by
  refine sum_congr rfl fun n hn ↦ congrArg (fun u : ℝ ↦ u * W n) ?_
  simp only [ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro uv huv
  obtain ⟨he, hne⟩ := Nat.mem_divisorsAntidiagonal.mp huv
  have hd := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (show uv.1 ∣ n from ⟨uv.2, he.symm⟩)
  rw [hf uv.1 (hd.trans_lt (Finset.mem_range.mp hn))]

/-- The finite signed Gaussian window needs inverse Euler coefficients only
at divisors below its norm cutoff. -/
theorem gaussian_parity_weighted_dyadic_of_prefix (N : ℕ) (W : ℕ → ℝ) (h2 : W 2 = 0)
    (f : ArithmeticFunction ℝ) (hf : ∀ d, d < 2*N → f d = gaussianInverseCoeff d) :
    let c := fun n : ℕ ↦ (1 + (ZMod.χ₄ n : ℝ)) * vonMangoldt n
    (∑ n ∈ range (2*N), (f * gaussianParityLog) n * W n) =
      2 * (∑ m ∈ range N, c m * W (2*m)) - ∑ n ∈ range (2*N), c n * W n :=
  (gaussian_parity_prefix_agrees N W f hf).trans (gaussian_parity_weighted_dyadic_range N W h2)

/-- A finite inverse Euler prefix recovers the full adjacent-scale sum,
including its correction at norm two, for arbitrary real weights. -/
theorem gaussian_parity_weighted_dyadic_of_prefix_with_atom (N : ℕ) (hN : 1 < N)
    (W : ℕ → ℝ) (f : ArithmeticFunction ℝ) (hf : ∀ d, d < 2*N → f d = gaussianInverseCoeff d) :
    let c := fun n : ℕ ↦ (1 + (ZMod.χ₄ n : ℝ)) * vonMangoldt n
    (∑ n ∈ range (2*N), (f * gaussianParityLog) n * W n) =
      2 * (∑ m ∈ range N, c m * W (2*m)) - (∑ n ∈ range (2*N), c n * W n) +
        2 * Real.log 2 * W 2 :=
  (gaussian_parity_prefix_agrees N W f hf).trans (gaussian_parity_weighted_dyadic_range_with_atom N hN W)

/-- The signed observable is the alternating character on the two parity
cosets of the Gaussian lattice. The first sum samples the actual (1+i) image. -/
theorem gaussianParityEquiv_tsum (F : ℤ × ℤ → ℝ) (hF : Summable F) :
    (∑' w : ℤ × ℤ, (if (w.1 + w.2) % 2 = 0 then 1 else -1) * F w) =
      2 * (∑' z : ℤ × ℤ, F (gaussianParityEquiv z).val) - ∑' w, F w := by
  let E : Set (ℤ × ℤ) := {w | (w.1 + w.2) % 2 = 0}
  have hreindex : (∑' z : ℤ × ℤ, F (gaussianParityEquiv z).val) =
      ∑' w, E.indicator F w := by
    exact (gaussianParityEquiv.tsum_eq (fun w ↦ F w.val)).trans (tsum_subtype E F)
  rw [hreindex, ←tsum_mul_left, ←((hF.indicator E).mul_left 2).tsum_sub hF]
  apply tsum_congr
  intro w
  by_cases hw : w ∈ E
  · rw [Set.indicator_of_mem hw, if_pos (show (w.1+w.2)%2 = 0 from hw)]
    ring
  · rw [Set.indicator_of_notMem hw, if_neg (show ¬(w.1+w.2)%2 = 0 from hw)]
    ring

private theorem prime_convolution {p : ℕ} (hp : p.Prime) (f g : ArithmeticFunction ℝ) :
    (f * g) p = f 1 * g p + f p * g 1 := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun i j ↦ f i * g j), hp.divisors]
  simp [hp.ne_one.symm, hp.pos]

/-- The signed tail has coefficient minus two at every split rational prime. -/
theorem gaussianInverseCoeff_split_prime {p : ℕ} (hp : p.Prime) (hs : p % 4 = 1) :
    gaussianInverseCoeff p = -2 := by
  rw [gaussianInverseCoeff, prime_convolution hp]
  simp only [pmul_apply, intCoe_apply, moebius_apply_prime hp, Int.cast_neg,
    Int.cast_one, moebius_apply_one]
  have hc : gaussianCharCoeff p = 1 := by
    change ((ZMod.χ₄ p : ℤ) : ℝ) = 1
    rw [ZMod.χ₄_nat_one_mod_four hs, Int.cast_one]
  rw [hc]
  norm_num [gaussianCharCoeff, ZMod.χ₄_nat_eq_if_mod_four]

private theorem gaussianIdealCoeff_prime {p : ℕ} (hp : p.Prime) :
    gaussianIdealCoeff p = 1 + (ZMod.χ₄ p : ℝ) := by
  rw [gaussianIdealCoeff, prime_convolution hp]
  norm_num [gaussianCharCoeff, natCoe_apply, hp.ne_zero, ZMod.χ₄_nat_eq_if_mod_four]
  exact add_comm _ _

/-- In a window ending before the norm 4, the signed logarithmic lattice
packet has the single surviving contribution from the ramified norm 2. -/
theorem gaussianParityLog_first_window (w : ℕ → ℝ) (N : ℕ) (hN : 2 < N)
    (hw : ∀ n, 4 ≤ n → w n = 0) :
    (∑ n ∈ range N, gaussianParityLog n * w n) = Real.log 2 * w 2 := by
  have ha₂ : gaussianIdealCoeff 2 = 1 := by
    rw [gaussianIdealCoeff_prime Nat.prime_two]
    norm_num [ZMod.χ₄_nat_eq_if_mod_four]
  have ha₃ : gaussianIdealCoeff 3 = 0 := by
    rw [gaussianIdealCoeff_prime Nat.prime_three]
    norm_num [ZMod.χ₄_nat_eq_if_mod_four]
  rw [sum_eq_single 2]
  · simp [gaussianParityLog, ha₂]
  · intro n _ hn
    by_cases h : 4 ≤ n
    · rw [hw n h, mul_zero]
    · interval_cases n <;> simp_all [gaussianParityLog]
  · simp [hN]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.gaussianInverseCoeff_mul_idealCoeff
#print axioms CompactDualSpectrum.gaussianInverseCoeff_mul_logged_ideal
#print axioms CompactDualSpectrum.gaussianIdealCoeff_double
#print axioms CompactDualSpectrum.gaussian_ramified_parity_log
#print axioms CompactDualSpectrum.gaussianParityEquiv
#print axioms CompactDualSpectrum.gaussianParityEquiv_norm

#print axioms CompactDualSpectrum.gaussianInverseCoeff_mul_parityLog
#print axioms CompactDualSpectrum.gaussian_parity_weighted_dyadic

#print axioms CompactDualSpectrum.gaussian_parity_weighted_dyadic_range
#print axioms CompactDualSpectrum.gaussian_parity_weighted_dyadic_of_prefix
#print axioms CompactDualSpectrum.gaussian_parity_weighted_dyadic_range_with_atom
#print axioms CompactDualSpectrum.gaussian_parity_weighted_dyadic_of_prefix_with_atom

#print axioms CompactDualSpectrum.gaussianInverseCoeff_split_prime
#print axioms CompactDualSpectrum.gaussianParityLog_first_window
#print axioms CompactDualSpectrum.gaussianParityEquiv_tsum
