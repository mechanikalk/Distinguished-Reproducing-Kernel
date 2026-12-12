import PrimeCyclotomicSample
import Mathlib.Data.Nat.Totient

/-!
The canonical polynomials have degree less than n. The defect evaluated at one
counts the missing residues. This remains a nonnegative integer after any cyclic
fold. At prime orders we can instead recover its residue from a single primitive
sample. All statements concern exact arithmetic and do not assume a sample oracle.
-/

open Polynomial Finset
namespace CompactDualSpectrum

noncomputable def coprimalityPolynomial (n : ℕ) : ℤ[X] :=
  ∑ k ∈ (range n).filter (fun k ↦ k.Coprime n), X ^ k

noncomputable def fullResiduePolynomial (n : ℕ) : ℤ[X] :=
  ∑ k ∈ (range n).erase 0, X ^ k

theorem coprimalityPolynomial_of_prime {n : ℕ} (hn : n.Prime) :
    coprimalityPolynomial n = fullResiduePolynomial n := by
  have h : (range n).filter (fun k ↦ k.Coprime n) = (range n).erase 0 := by
    ext k
    simp only [mem_filter, mem_erase, mem_range]
    rw [Nat.coprime_comm, hn.coprime_iff_not_dvd]
    exact ⟨fun ⟨hlt, hd⟩ ↦ ⟨fun he ↦ hd (he ▸ dvd_zero _), hlt⟩,
      fun ⟨hk, hlt⟩ ↦ ⟨hlt, fun hd ↦ (not_le.mpr hlt) (Nat.le_of_dvd (by omega) hd)⟩⟩
  rw [coprimalityPolynomial, fullResiduePolynomial, h]

theorem eval_one_coprimalityPolynomial (n : ℕ) :
    (coprimalityPolynomial n).eval 1 = (n.totient : ℤ) := by
  change evalRingHom (1 : ℤ) _ = _
  simp [coprimalityPolynomial, Nat.totient_eq_card_coprime, Nat.coprime_comm (n := n)]

theorem eval_one_fullResiduePolynomial {n : ℕ} (hn : 1 < n) :
    (fullResiduePolynomial n).eval 1 = (n : ℤ) - 1 := by
  change evalRingHom (1 : ℤ) _ = _
  simp [fullResiduePolynomial, card_erase_of_mem (mem_range.mpr (show 0 < n by omega)),
    Nat.cast_sub (show 1 ≤ n by omega)]

/-- Any positive fold retains the yes/no decision over the integers. -/
theorem prime_iff_cyclic_fold {n : ℕ} (hn : 1 < n) (r : ℕ) :
    n.Prime ↔ X ^ r - 1 ∣ fullResiduePolynomial n - coprimalityPolynomial n := by
  constructor
  · intro hp
    rw [coprimalityPolynomial_of_prime hp, sub_self]
    exact dvd_zero _
  intro hd
  have he := eval_dvd (x := (1 : ℤ)) hd
  rw [eval_sub, eval_pow, eval_X, one_pow, eval_one, sub_self, zero_dvd_iff,
    eval_sub, eval_one_fullResiduePolynomial hn, eval_one_coprimalityPolynomial] at he
  exact (Nat.totient_eq_iff_prime (by omega : 0 < n)).mp (by omega)

/-- A family of nonconstant harmonics of auxiliary prime orders suffices.
The auxiliary orders need not divide n. Each sample can equivalently be taken
as a remainder modulo the corresponding cyclotomic polynomial. -/
theorem prime_iff_primitive_samples {n : ℕ} (hn : 1 < n) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (hsize : n ≤ ∏ p ∈ s, p)
    (z : ℕ → ℂ) (hz : ∀ p ∈ s, IsPrimitiveRoot (z p) p) :
    n.Prime ↔ ∀ p ∈ s, (coprimalityPolynomial n).eval₂ (Int.castRingHom ℂ) (z p) =
      (fullResiduePolynomial n).eval₂ (Int.castRingHom ℂ) (z p) := by
  constructor
  · intro hp
    rw [coprimalityPolynomial_of_prime hp]
    exact fun _ _ ↦ rfl
  intro he
  by_contra hc
  have hlt := Nat.totient_lt n hn
  have hne := mt (Nat.totient_eq_iff_prime (by omega : 0 < n)).mp hc
  let d := n - 1 - n.totient
  have hd : 0 < d := by unfold d; omega
  have hsub : s ⊆ d.primeFactors := by
    intro p hp
    have h := prime_dvd_eval_one_sub_of_eval₂_eq (hs p hp) (hz p hp) (he p hp).symm
    rw [eval_one_fullResiduePolynomial hn, eval_one_coprimalityPolynomial,
      show (n : ℤ) - 1 - (n.totient : ℤ) = (d : ℤ) by unfold d; omega] at h
    exact Nat.mem_primeFactors.mpr ⟨hs p hp, by exact_mod_cast h, hd.ne'⟩
  have hdiv := (prod_dvd_prod_of_subset s d.primeFactors id hsub).trans
    (Nat.prod_primeFactors_dvd d)
  have hle : (∏ p ∈ s, p) ≤ d := Nat.le_of_dvd hd hdiv
  unfold d at hle
  omega

end CompactDualSpectrum

#print axioms CompactDualSpectrum.coprimalityPolynomial_of_prime
#print axioms CompactDualSpectrum.eval_one_coprimalityPolynomial
#print axioms CompactDualSpectrum.eval_one_fullResiduePolynomial
#print axioms CompactDualSpectrum.prime_iff_cyclic_fold
#print axioms CompactDualSpectrum.prime_iff_primitive_samples
