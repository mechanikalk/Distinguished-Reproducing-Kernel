import RamifiedGaussianWindow

noncomputable section
open Finset ArithmeticFunction
namespace CompactDualSpectrum

/-- A single coefficient at a positive norm. -/
def gaussianNormAtom (q : ℕ) (a : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = q ∧ q ≠ 0 then a else 0,
    if_neg (fun h ↦ h.2 h.1.symm)⟩

theorem gaussianNormAtom_apply {q : ℕ} (hq : q ≠ 0) (a : ℝ) (n : ℕ) :
    gaussianNormAtom q a n = if n = q then a else 0 := by
  simp [gaussianNormAtom, hq]

/-- Dirichlet convolution with one atom is a shift to multiples of q. -/
theorem gaussianNormAtom_mul_apply {q : ℕ} (hq : q ≠ 0) (a : ℝ)
    (f : ArithmeticFunction ℝ) (n : ℕ) :
    (gaussianNormAtom q a * f) n = if q ∣ n then a * f (n/q) else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun i j ↦ gaussianNormAtom q a i * f j)]
  simp_rw [gaussianNormAtom_apply hq, ite_mul, zero_mul]
  rw [sum_ite_eq']
  simp [Nat.mem_divisors, hn]

/-- The inverse local Euler polynomial of ζ(s)L(s,χ₄). -/
def gaussianEulerFactor (p : ℕ) : ArithmeticFunction ℝ :=
  (1 - gaussianNormAtom p 1) * (1 - gaussianNormAtom p (gaussianCharCoeff p))

def gaussianEulerPrefix (S : Finset ℕ) : ArithmeticFunction ℝ :=
  ∏ p ∈ S, gaussianEulerFactor p

theorem gaussianEulerFactor_eq {p : ℕ} (hp : p ≠ 0) :
    gaussianEulerFactor p = 1 - gaussianNormAtom p (1 + gaussianCharCoeff p) +
      gaussianNormAtom (p*p) (gaussianCharCoeff p) := by
  have hadd : gaussianNormAtom p 1 + gaussianNormAtom p (gaussianCharCoeff p) =
      gaussianNormAtom p (1 + gaussianCharCoeff p) := by
    ext n
    simp only [add_apply, gaussianNormAtom_apply hp]
    split_ifs <;> simp
  have hmul : gaussianNormAtom p 1 * gaussianNormAtom p (gaussianCharCoeff p) =
      gaussianNormAtom (p*p) (gaussianCharCoeff p) := by
    ext n
    rw [gaussianNormAtom_mul_apply hp, gaussianNormAtom_apply hp,
      gaussianNormAtom_apply (mul_ne_zero hp hp)]
    by_cases hd : p ∣ n
    · have hiff : n / p = p ↔ n = p * p := by
        constructor
        · intro he
          calc
            n = (n/p)*p := (Nat.div_mul_cancel hd).symm
            _ = p*p := by rw [he]
        · rintro rfl
          exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hp)
      simp [hd, hiff]
    · have hne : n ≠ p * p := fun he ↦ hd (he ▸ dvd_mul_right p p)
      simp [hd, hne]
  rw [gaussianEulerFactor, ← hadd, ← hmul]
  ring

/-- The inverse Euler polynomials commute under Dirichlet convolution.
Appending one to a prefix gives the three-scale recursion on coefficients. -/
theorem gaussianEulerPrefix_insert_convolve {p : ℕ} {S : Finset ℕ}
    (hp : p ≠ 0) (hmem : p ∉ S) (f : ArithmeticFunction ℝ) :
    gaussianEulerPrefix (insert p S) * f =
      gaussianEulerPrefix S * f -
        gaussianNormAtom p (1 + gaussianCharCoeff p) * (gaussianEulerPrefix S * f) +
        gaussianNormAtom (p*p) (gaussianCharCoeff p) * (gaussianEulerPrefix S * f) := by
  rw [gaussianEulerPrefix, prod_insert hmem, gaussianEulerFactor_eq hp]
  change (_ * gaussianEulerPrefix S) * f = _
  ring

/-- Natural-scale form, including the divisibility indicators at each scale. -/
theorem gaussianEulerPrefix_insert_apply {p : ℕ} {S : Finset ℕ}
    (hp : p ≠ 0) (hmem : p ∉ S) (f : ArithmeticFunction ℝ) (n : ℕ) :
    let g := gaussianEulerPrefix S * f
    (gaussianEulerPrefix (insert p S) * f) n =
      g n - (if p ∣ n then (1 + gaussianCharCoeff p)*g (n/p) else 0) +
        (if p*p ∣ n then gaussianCharCoeff p*g (n/(p*p)) else 0) := by
  dsimp only
  rw [gaussianEulerPrefix_insert_convolve hp hmem f, add_apply]
  rw [show ∀ u v : ArithmeticFunction ℝ, (u-v) n = u n - v n from fun _ _ ↦ rfl]
  rw [gaussianNormAtom_mul_apply hp, gaussianNormAtom_mul_apply (mul_ne_zero hp hp)]

theorem gaussianEulerFactor_ramified :
    gaussianEulerFactor 2 = 1 - gaussianNormAtom 2 1 := by
  rw [gaussianEulerFactor_eq (by decide)]
  have hc : gaussianCharCoeff 2 = 0 := by norm_num [gaussianCharCoeff, ZMod.χ₄_nat_eq_if_mod_four]
  have hz (q : ℕ) : gaussianNormAtom q 0 = 0 := by
    ext n
    simp [gaussianNormAtom]
  rw [hc, add_zero, hz, add_zero]

theorem gaussianEulerFactor_split {p : ℕ} (hp : p.Prime) (hs : p % 4 = 1) :
    gaussianEulerFactor p = 1 - gaussianNormAtom p 2 + gaussianNormAtom (p*p) 1 := by
  have hodd : p % 2 ≠ 0 := by omega
  have hc : gaussianCharCoeff p = 1 := by
    change (ZMod.χ₄ p : ℝ) = 1
    rw [ZMod.χ₄_nat_eq_if_mod_four, if_neg hodd, if_pos hs, Int.cast_one]
  rw [gaussianEulerFactor_eq hp.ne_zero, hc]
  norm_num

theorem gaussianEulerFactor_inert {p : ℕ} (hp : p.Prime) (hi : p % 4 = 3) :
    gaussianEulerFactor p = 1 - gaussianNormAtom (p*p) 1 := by
  have hodd : p % 2 ≠ 0 := by omega
  have hc : gaussianCharCoeff p = -1 := by
    change (ZMod.χ₄ p : ℝ) = -1
    rw [ZMod.χ₄_nat_eq_if_mod_four, if_neg hodd, if_neg (by omega : ¬p % 4 = 1)]
    norm_num
  rw [gaussianEulerFactor_eq hp.ne_zero, hc]
  ext n
  simp only [add_apply]
  change ((1 : ArithmeticFunction ℝ) n - _ + _) = ((1 : ArithmeticFunction ℝ) n - _)
  simp [gaussianNormAtom_apply hp.ne_zero, gaussianNormAtom_apply (mul_ne_zero hp.ne_zero hp.ne_zero)]
  split_ifs <;> ring

end CompactDualSpectrum

#print axioms CompactDualSpectrum.gaussianNormAtom_mul_apply
#print axioms CompactDualSpectrum.gaussianEulerFactor_eq
#print axioms CompactDualSpectrum.gaussianEulerPrefix_insert_convolve
#print axioms CompactDualSpectrum.gaussianEulerPrefix_insert_apply
#print axioms CompactDualSpectrum.gaussianEulerFactor_ramified
#print axioms CompactDualSpectrum.gaussianEulerFactor_split
#print axioms CompactDualSpectrum.gaussianEulerFactor_inert
