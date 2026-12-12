import SriramRamanujanModes

open Finset
noncomputable section
namespace CompactDualSpectrum

private def divisorSpike (d a : ℕ) : ℝ := if d ∣ a then d else 0

/-- Real values of the coprimality Fourier transform for a prime modulus. -/
def primeCoprimalityMode (p a : ℕ) : ℝ := divisorSpike p a - 1

/-- The prime mode is the actual Fourier sum at residue a. -/
theorem primeCoprimalityMode_fourier {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (primeCoprimalityMode p a : ℂ) =
      ∑ k ∈ (range p).filter (fun k ↦ k.Coprime p),
        (Complex.exp (2 * Real.pi * Complex.I / p) ^ a) ^ k := by
  let e := Complex.exp (2 * Real.pi * Complex.I / p)
  have he : IsPrimitiveRoot e p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hset : (range p).filter (fun k ↦ k.Coprime p) = (range p).erase 0 := by
    ext k
    have hcop : k.Coprime p ↔ ¬p ∣ k := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    simp only [mem_filter, mem_erase, mem_range, hcop]
    constructor
    · rintro ⟨hk, h⟩
      exact ⟨fun h0 ↦ h (h0 ▸ dvd_zero p), hk⟩
    · rintro ⟨h0, hk⟩
      exact ⟨hk, fun h ↦ hk.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h)⟩
  rw [hset]
  have hsum := sum_erase_add (range p) (fun k ↦ (e^a)^k) (mem_range.mpr hp.pos : 0 ∈ range p)
  change (primeCoprimalityMode p a : ℂ) = ∑ k ∈ (range p).erase 0, (e^a)^k
  by_cases hd : p ∣ a
  · rw [(he.pow_eq_one_iff_dvd a).mpr hd]
    simp [primeCoprimalityMode, divisorSpike, hd, card_erase_of_mem (mem_range.mpr hp.pos),
      Nat.cast_sub hp.one_le]
  · have hzero := (he.pow_of_coprime a (hp.coprime_iff_not_dvd.mpr hd).symm).geom_sum_eq_zero hp.one_lt
    simp only [pow_zero, hzero] at hsum
    simp only [primeCoprimalityMode, divisorSpike, if_neg hd, zero_sub, Complex.ofReal_neg,
      Complex.ofReal_one]
    linear_combination -hsum

theorem primeCoprimalityMode_at_one {p : ℕ} (hp : p.Prime) :
    (primeCoprimalityMode p 1 : ℂ) = coprimalityFirstMode p := by
  simpa [coprimalityFirstMode] using primeCoprimalityMode_fourier hp 1

private theorem sum_divisorSpike {d Q : ℕ} (hd : 0 < d) (hQ : d ∣ Q) :
    ∑ a ∈ range Q, divisorSpike d a = Q := by
  obtain ⟨k, rfl⟩ := hQ
  have hf : (range (d*k)).filter (fun a ↦ d ∣ a) = (range k).image (fun m ↦ d*m) := by
    ext a
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨h, m, rfl⟩
      exact ⟨m, Nat.lt_of_mul_lt_mul_left h, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hm hd, dvd_mul_right _ _⟩
  have hi : Function.Injective (fun m : ℕ ↦ d*m) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd h
  simp only [divisorSpike, ←sum_filter, sum_const, hf, card_image_of_injective _ hi, card_range,
    nsmul_eq_mul, Nat.cast_mul, mul_comm (k:ℝ)]

private theorem divisorSpike_mul {p q : ℕ} (hc : p.Coprime q) (a : ℕ) :
    divisorSpike p a * divisorSpike q a = divisorSpike (p*q) a := by
  have h : p*q ∣ a ↔ p ∣ a ∧ q ∣ a :=
    ⟨fun ha ↦ ⟨(dvd_mul_right p q).trans ha, (dvd_mul_left q p).trans ha⟩,
     fun ha ↦ hc.mul_dvd_of_dvd_of_dvd ha.1 ha.2⟩
  by_cases hp : p ∣ a <;> by_cases hq : q ∣ a <;> simp [divisorSpike, h, hp, hq]

/-- Complete-period orthogonality with the exact diagonal normalization. -/
theorem primeCoprimalityMode_correlation {p q Q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpQ : p ∣ Q) (hqQ : q ∣ Q) :
    ∑ a ∈ range Q, primeCoprimalityMode p a * primeCoprimalityMode q a =
      if p = q then (Q:ℝ)*(p-1) else 0 := by
  simp only [primeCoprimalityMode, sub_mul, mul_sub, one_mul, mul_one, sum_sub_distrib,
    sum_divisorSpike hp.pos hpQ, sum_divisorSpike hq.pos hqQ, sum_const, card_range,
    nsmul_eq_mul, mul_one]
  by_cases he : p = q
  · subst q
    have hs (a : ℕ) : divisorSpike p a * divisorSpike p a = (p:ℝ)*divisorSpike p a := by
      by_cases h : p ∣ a <;> simp [divisorSpike, h]
    simp_rw [hs]
    rw [← mul_sum, sum_divisorSpike hp.pos hpQ, if_true]
    ring
  · have hc := (Nat.coprime_primes hp hq).mpr he
    simp_rw [divisorSpike_mul hc]
    rw [sum_divisorSpike (Nat.mul_pos hp.pos hq.pos) (hc.mul_dvd_of_dvd_of_dvd hpQ hqQ), if_neg he]
    ring

/-- Distinct prime modes have correlation +1 at every reduced residue.
All cancellation of their cross term over the complete period occurs
between the reduced and non-reduced residue classes. -/
theorem primeCoprimalityMode_unit_and_nonunit_correlation {p q Q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hne : p ≠ q) (hpQ : p ∣ Q) (hqQ : q ∣ Q) :
    (∑ a ∈ (range Q).filter Q.Coprime, primeCoprimalityMode p a * primeCoprimalityMode q a) =
      (Nat.totient Q : ℝ) ∧
    (∑ a ∈ (range Q).filter (fun a ↦ ¬Q.Coprime a), primeCoprimalityMode p a *
      primeCoprimalityMode q a) = -(Nat.totient Q : ℝ) := by
  have hunit : (∑ a ∈ (range Q).filter Q.Coprime, primeCoprimalityMode p a *
      primeCoprimalityMode q a) = (Nat.totient Q : ℝ) := by
    calc
      _ = ∑ _a ∈ (range Q).filter Q.Coprime, (1 : ℝ) := by
        apply sum_congr rfl
        intro a ha
        have hc := (mem_filter.mp ha).2
        simp [primeCoprimalityMode, divisorSpike, hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hpQ),
          hq.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hqQ)]
      _ = _ := by simp [Nat.totient_eq_card_coprime]
  refine ⟨hunit, ?_⟩
  have hsum := sum_filter_add_sum_filter_not (range Q) Q.Coprime
    (fun a ↦ primeCoprimalityMode p a * primeCoprimalityMode q a)
  rw [primeCoprimalityMode_correlation hp hq hpQ hqQ, if_neg hne, hunit] at hsum
  linarith

/-- Averaging the squared prime-mode sum across a full common period kills
every cross term between distinct moduli. -/
theorem primeCoprimalityMode_second_moment (S : Finset ℕ) (A : ℕ → ℝ) {Q : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hQ : ∀ p ∈ S, p ∣ Q) :
    (∑ a ∈ range Q, (∑ p ∈ S, A p * primeCoprimalityMode p a)^2) =
      (Q:ℝ) * ∑ p ∈ S, (A p)^2 * (p-1) := by
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [sum_comm]
  calc
    _ = ∑ q ∈ S, (A p * A q) * ∑ a ∈ range Q,
          primeCoprimalityMode p a * primeCoprimalityMode q a := by
      apply sum_congr rfl
      intro q _
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [sum_eq_single_of_mem p hp (fun q hq hne ↦ by
        rw [primeCoprimalityMode_correlation (hprime p hp) (hprime q hq) (hQ p hp) (hQ q hq),
          if_neg hne.symm, mul_zero])]
      rw [primeCoprimalityMode_correlation (hprime p hp) (hprime p hp) (hQ p hp) (hQ p hp),
        if_pos rfl]
      ring

/-- At the physical coefficient index one, all individual split-prime
inverse coefficients have exactly the same sign. -/
theorem split_prime_modes_at_one (S : Finset ℕ) (A : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 1) :
    (∑ p ∈ S, A p * gaussianInverseCoeff p) =
      2 * (∑ p ∈ S, A p * primeCoprimalityMode p 1) ∧
    (∑ p ∈ S, A p * primeCoprimalityMode p 1) = -∑ p ∈ S, A p := by
  have hm (p) (hp : p ∈ S) : primeCoprimalityMode p 1 = -1 := by
    simp [primeCoprimalityMode, divisorSpike, (hS p hp).1.not_dvd_one]
  constructor
  · rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [gaussianInverseCoeff_split_prime (hS p hp).1 (hS p hp).2, hm p hp]
    ring
  · rw [← sum_neg_distrib]
    exact sum_congr rfl fun p hp ↦ by rw [hm p hp]; ring

/-- The Fourier mode of the coprimality indicator at an arbitrary integer frequency. -/
def coprimalityMode (n a : ℕ) : ℂ :=
  ∑ k ∈ (range n).filter (fun k ↦ k.Coprime n),
    (Complex.exp (2 * Real.pi * Complex.I / n) ^ a) ^ k

private theorem coprimalityMode_eq_roots (n a : ℕ) :
    coprimalityMode n a = ∑ z ∈ primitiveRoots n ℂ, z^a := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [coprimalityMode]
  letI : NeZero n := ⟨hn.ne'⟩
  let e := Complex.exp (2 * Real.pi * Complex.I / n)
  have he : IsPrimitiveRoot e n := Complex.isPrimitiveRoot_exp n hn.ne'
  unfold coprimalityMode
  apply sum_bij (fun k _ ↦ e^k)
  · intro k hk
    exact (mem_primitiveRoots hn).2 (he.pow_of_coprime k (mem_filter.mp hk).2)
  · intro i hi j hj hij
    exact he.pow_inj (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) hij
  · intro z hz
    obtain ⟨k, hk, hc, heq⟩ := he.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hn).mp hz)
    exact ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, hc⟩, heq⟩
  · intro k _
    exact pow_right_comm e a k

/-- Orthogonality of all pairs of Ramanujan modes over a common period,
including composite moduli occurring in the Gaussian inverse coefficient. -/
theorem coprimalityMode_full_correlation {u v Q : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huQ : u ∣ Q) (hvQ : v ∣ Q) :
    ∑ a ∈ range Q, coprimalityMode u a * coprimalityMode v a =
      if u = v then (Q:ℂ) * Nat.totient u else 0 := by
  classical
  simp_rw [coprimalityMode_eq_roots, sum_mul, mul_sum, ←mul_pow]
  rw [sum_comm]
  have inner (z : ℂ) (hz : z ∈ primitiveRoots u ℂ) :
      (∑ a ∈ range Q, ∑ w ∈ primitiveRoots v ℂ, (z*w)^a) =
        (if u = v then (Q : ℂ) else 0) := by
    rw [sum_comm]
    have hz' := (mem_primitiveRoots hu).mp hz
    have hz0 := hz'.ne_zero hu.ne'
    have geom (w : ℂ) (hw : w ∈ primitiveRoots v ℂ) :
        (∑ a ∈ range Q, (z*w)^a) = if w = z⁻¹ then (Q : ℂ) else 0 := by
      by_cases hinv : w = z⁻¹
      · simp [hinv, hz0]
      · rw [if_neg hinv]
        have hne : z*w ≠ 1 := fun h ↦ hinv (inv_eq_of_mul_eq_one_right h).symm
        have hp : (z*w)^Q = 1 := by
          rw [mul_pow, (hz'.pow_eq_one_iff_dvd Q).mpr huQ,
            (((mem_primitiveRoots hv).mp hw).pow_eq_one_iff_dvd Q).mpr hvQ, one_mul]
        have hs := geom_sum_mul (z*w) Q
        rw [hp, sub_self] at hs
        exact (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hne)
    rw [sum_congr rfl geom, sum_ite_eq']
    by_cases he : u = v
    · subst v
      simp [(mem_primitiveRoots hu).mpr hz'.inv]
    · have hn : z⁻¹ ∉ primitiveRoots v ℂ :=
        fun h ↦ he (hz'.inv.unique ((mem_primitiveRoots hv).mp h))
      simp [he, hn]
  rw [sum_congr rfl inner]
  by_cases he : u = v <;> simp [he, Complex.card_primitiveRoots, mul_comm]

theorem coprimalityMode_unit_frequency {n a : ℕ} (ha : a.Coprime n) :
    coprimalityMode n a = coprimalityFirstMode n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [coprimalityMode, coprimalityFirstMode]
  letI : NeZero n := ⟨hn.ne'⟩
  let e := Complex.exp (2 * Real.pi * Complex.I / n) ^ a
  have he : IsPrimitiveRoot e n := (Complex.isPrimitiveRoot_exp n hn.ne').pow_of_coprime a ha
  rw [coprimalityFirstMode_eq_sum_primitiveRoots]
  change (∑ k ∈ (range n).filter (fun k ↦ k.Coprime n), e^k) = _
  apply sum_bij (fun k _ ↦ e^k)
  · intro k hk
    exact (mem_primitiveRoots hn).2 (he.pow_of_coprime k (mem_filter.mp hk).2)
  · intro i hi j hj hij
    exact he.pow_inj (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) hij
  · intro z hz
    obtain ⟨k, hk, hc, heq⟩ := he.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hn).mp hz)
    exact ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, hc⟩, heq⟩
  · intros
    rfl

/-- The complete parity-log expression with both coprimality modes evaluated
at the same integer frequency. At one this is the actual arithmetic value. -/
def completedModeWindow (N : ℕ) (W : ℕ → ℝ) (a : ℕ) : ℂ :=
  ∑ n ∈ range (2*N), (∑ dt ∈ n.divisorsAntidiagonal,
    (∑ uv ∈ dt.1.divisorsAntidiagonal, (ZMod.χ₄ uv.2 : ℂ) *
      coprimalityMode uv.1 a * coprimalityMode uv.2 a) * (gaussianParityLog dt.2 : ℂ)) *
    (W n : ℂ)

/-- The diagonal Gaussian inverse modes are supported at square indices. -/
def diagonalModeCoeff (d : ℕ) : ℂ :=
  ∑ uv ∈ d.divisorsAntidiagonal, if uv.1 = uv.2 then
    (ZMod.χ₄ uv.2 : ℂ) * Nat.totient uv.1 else 0

theorem diagonalModeCoeff_of_not_square {d : ℕ} (hd : ¬ IsSquare d) :
    diagonalModeCoeff d = 0 := by
  apply sum_eq_zero
  intro uv huv
  apply if_neg
  intro he
  have hp := (Nat.mem_divisorsAntidiagonal.mp huv).1
  exact hd ⟨uv.1, by simpa [←he] using hp.symm⟩

/-- Averaging the completed Gaussian expression retains only equal divisor
pairs. No modulus in the finite prime window is omitted. -/
theorem completedModeWindow_period_sum (N Q : ℕ) (W : ℕ → ℝ)
    (hQ : ∀ n : ℕ, 0 < n → n < 2*N → n ∣ Q) :
    ∑ a ∈ range Q, completedModeWindow N W a =
      (Q:ℂ) * ∑ n ∈ range (2*N), (∑ dt ∈ n.divisorsAntidiagonal,
        diagonalModeCoeff dt.1 * (gaussianParityLog dt.2 : ℂ)) * (W n : ℂ) := by
  have hpair (d : ℕ) (hdQ : d ∣ Q) :
      (∑ a ∈ range Q, ∑ uv ∈ d.divisorsAntidiagonal, (ZMod.χ₄ uv.2 : ℂ) *
        coprimalityMode uv.1 a * coprimalityMode uv.2 a) =
      (Q:ℂ) * diagonalModeCoeff d := by
    rw [sum_comm, diagonalModeCoeff, mul_sum]
    apply sum_congr rfl
    intro uv huv
    obtain ⟨he, hne⟩ := Nat.mem_divisorsAntidiagonal.mp huv
    have hn : uv.1 * uv.2 ≠ 0 := he ▸ hne
    have h1 := (show uv.1 ∣ d from ⟨uv.2, he.symm⟩).trans hdQ
    have h2 := (show uv.2 ∣ d from ⟨uv.1, by rw [mul_comm, he]⟩).trans hdQ
    simp_rw [mul_assoc]
    rw [← mul_sum, coprimalityMode_full_correlation (Nat.pos_of_ne_zero (left_ne_zero_of_mul hn))
      (Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)) h1 h2]
    by_cases h : uv.1 = uv.2 <;> simp [h, mul_left_comm]
  unfold completedModeWindow
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [← sum_mul, ← mul_assoc, sum_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro dt hdt
  obtain ⟨he, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hdt
  have hd := (show dt.1 ∣ n from ⟨dt.2, he.symm⟩).trans
    (hQ n (Nat.pos_of_ne_zero hne) (mem_range.mp hn))
  rw [←sum_mul, hpair _ hd, mul_assoc]

/-- The original signed Gaussian prime sum is repeated on every reduced
residue class of a common period of the coefficient moduli. -/
theorem completedModeWindow_eq_signed_of_coprime (N Q : ℕ) (W : ℕ → ℝ) (h2 : W 2 = 0)
    (hQ : ∀ n : ℕ, 0 < n → n < 2*N → n ∣ Q) {a : ℕ} (ha : Q.Coprime a) :
    let c := fun n : ℕ ↦ (1 + (ZMod.χ₄ n : ℝ)) * ArithmeticFunction.vonMangoldt n
    completedModeWindow N W a =
      ((2 * (∑ m ∈ range N, c m * W (2*m)) - ∑ n ∈ range (2*N), c n * W n : ℝ) : ℂ) := by
  dsimp only
  rw [gaussian_dyadic_range_eq_firstMode_sum N W h2]
  unfold completedModeWindow
  apply sum_congr rfl
  intro n hn
  congr 1
  apply sum_congr rfl
  intro dt hdt
  congr 1
  apply sum_congr rfl
  intro uv huv
  obtain ⟨ht, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hdt
  have hdiv : dt.1 ∣ Q := (show dt.1 ∣ n from ⟨dt.2, ht.symm⟩).trans
    (hQ n (Nat.pos_of_ne_zero hn0) (mem_range.mp hn))
  have huv' := (Nat.mem_divisorsAntidiagonal.mp huv).1
  have hu : uv.1 ∣ Q := (show uv.1 ∣ dt.1 from ⟨uv.2, huv'.symm⟩).trans hdiv
  have hv : uv.2 ∣ Q := (show uv.2 ∣ dt.1 from ⟨uv.1, by rw [mul_comm, huv']⟩).trans hdiv
  rw [coprimalityMode_unit_frequency (ha.coprime_dvd_left hu).symm,
    coprimalityMode_unit_frequency (ha.coprime_dvd_left hv).symm]

/-- A mean-square estimate for the full mode expression controls the
completed prime sum with the factor given by the number of unit residues.
The common-period hypothesis holds, for example, for Q=(2*N)!. -/
theorem signed_cutoff_square_le_mode_energy (N Q : ℕ) (W : ℕ → ℝ) (h2 : W 2 = 0)
    (hQ : ∀ n : ℕ, 0 < n → n < 2*N → n ∣ Q) :
    let c := fun n : ℕ ↦ (1 + (ZMod.χ₄ n : ℝ)) * ArithmeticFunction.vonMangoldt n
    (Nat.totient Q : ℝ) *
      (2 * (∑ m ∈ range N, c m * W (2*m)) - ∑ n ∈ range (2*N), c n * W n)^2 ≤
      ∑ a ∈ range Q, ‖completedModeWindow N W a‖^2 := by
  let c := fun n : ℕ ↦ (1 + (ZMod.χ₄ n : ℝ)) * ArithmeticFunction.vonMangoldt n
  let D := 2 * (∑ m ∈ range N, c m * W (2*m)) - ∑ n ∈ range (2*N), c n * W n
  change (Nat.totient Q : ℝ) * D^2 ≤ _
  calc
    _ = ∑ _a ∈ (range Q).filter Q.Coprime, D^2 := by
      simp [Nat.totient_eq_card_coprime]
    _ = ∑ a ∈ (range Q).filter Q.Coprime, ‖completedModeWindow N W a‖^2 := by
      apply sum_congr rfl
      intro a ha
      have he : completedModeWindow N W a = (D : ℂ) :=
        completedModeWindow_eq_signed_of_coprime N Q W h2 hQ (mem_filter.mp ha).2
      rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.primeCoprimalityMode_fourier
#print axioms CompactDualSpectrum.primeCoprimalityMode_at_one
#print axioms CompactDualSpectrum.primeCoprimalityMode_correlation
#print axioms CompactDualSpectrum.primeCoprimalityMode_unit_and_nonunit_correlation
#print axioms CompactDualSpectrum.primeCoprimalityMode_second_moment
#print axioms CompactDualSpectrum.split_prime_modes_at_one
#print axioms CompactDualSpectrum.coprimalityMode_unit_frequency
#print axioms CompactDualSpectrum.coprimalityMode_full_correlation
#print axioms CompactDualSpectrum.diagonalModeCoeff_of_not_square
#print axioms CompactDualSpectrum.completedModeWindow_period_sum
#print axioms CompactDualSpectrum.completedModeWindow_eq_signed_of_coprime
#print axioms CompactDualSpectrum.signed_cutoff_square_le_mode_energy
