import PrimeSeventyFixed
import PrimeTightObstruction

/-!
# A large prime in the projective dimension bound

A prime factor of the verified period of doubling remains coprime to
the common period after adjoining all seventieth roots of unity. Thus the
prime fixed-line bound applies over both coordinate fields. It does not
restrict the complex coefficients of the proposed transformation.
-/

namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

def bigPrime : ℕ := 2624747550333869278416773953

section Certificate

/- Replay just the prime certificates needed from the private proofs of
PrimePlanePeriod. Lean checks each trace identity and factorization. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem consPrime {q : ℕ} {qs : List ℕ} (h : q.Prime) (hs : ∀ a ∈ qs, Nat.Prime a) :
    ∀ a ∈ q :: qs, Nat.Prime a := List.forall_mem_cons.mpr ⟨h, hs⟩

private theorem endPrime : ∀ a ∈ ([] : List ℕ), Nat.Prime a := List.forall_mem_nil _

private theorem certify {n : ℕ} (hn : 5 ≤ n) (x : ℕ) (qs : List ℕ)
    (hq : ∀ q ∈ qs, Nat.Prime q) (ht : traceOrderCheck n x (n-1) qs = true) :
    n.Prime := traceOrderCheck_prime (by omega) (traceOrder_size hn) hq ht

private theorem prior5 : Nat.Prime 5 :=
  certify (by decide +kernel) 0 [2, 2]
    (consPrime Nat.prime_two (consPrime Nat.prime_two endPrime)) (by decide +kernel)

private theorem prior7 : Nat.Prime 7 :=
  certify (by decide +kernel) 1 [2, 3]
    (consPrime Nat.prime_two (consPrime Nat.prime_three endPrime)) (by decide +kernel)

private theorem prior11 : Nat.Prime 11 :=
  certify (by decide +kernel) 8 [2, 5]
    (consPrime Nat.prime_two (consPrime prior5 endPrime)) (by decide +kernel)

private theorem prior43 : Nat.Prime 43 :=
  certify (by decide +kernel) 32 [2, 3, 7]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior7 endPrime))) (by decide +kernel)

private theorem prior29 : Nat.Prime 29 :=
  certify (by decide +kernel) 17 [2, 2, 7]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime prior7 endPrime))) (by decide +kernel)

private theorem prior1297 : Nat.Prime 1297 :=
  certify (by decide +kernel) 918 [2, 2, 2, 2, 3, 3, 3, 3]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime Nat.prime_three endPrime)))))))) (by decide +kernel)

private theorem prior97 : Nat.Prime 97 :=
  certify (by decide +kernel) 44 [2, 2, 2, 2, 2, 3]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three endPrime)))))) (by decide +kernel)

private theorem prior16879 : Nat.Prime 16879 :=
  certify (by decide +kernel) 11256 [2, 3, 29, 97]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior29 (consPrime prior97 endPrime)))) (by decide +kernel)

private theorem prior127 : Nat.Prime 127 :=
  certify (by decide +kernel) 88 [2, 3, 3, 7]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime prior7 endPrime)))) (by decide +kernel)

private theorem prior151 : Nat.Prime 151 :=
  certify (by decide +kernel) 132 [2, 3, 5, 5]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior5 (consPrime prior5 endPrime)))) (by decide +kernel)

private theorem prior1511 : Nat.Prime 1511 :=
  certify (by decide +kernel) 1110 [2, 5, 151]
    (consPrime Nat.prime_two (consPrime prior5 (consPrime prior151 endPrime))) (by decide +kernel)

private theorem prior3023 : Nat.Prime 3023 :=
  certify (by decide +kernel) 1819 [2, 1511]
    (consPrime Nat.prime_two (consPrime prior1511 endPrime)) (by decide +kernel)

private theorem prior41 : Nat.Prime 41 :=
  certify (by decide +kernel) 13 [2, 2, 2, 5]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime prior5 endPrime)))) (by decide +kernel)

private theorem prior155317 : Nat.Prime 155317 :=
  certify (by decide +kernel) 62132 [2, 2, 3, 7, 43, 43]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior7 (consPrime prior43 (consPrime prior43 endPrime)))))) (by decide +kernel)

private theorem prior191039911 : Nat.Prime 191039911 :=
  certify (by decide +kernel) 127359944 [2, 3, 5, 41, 155317]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior5 (consPrime prior41 (consPrime prior155317 endPrime))))) (by decide +kernel)

private theorem prior208150935158385979 : Nat.Prime 208150935158385979 :=
  certify (by decide +kernel) 104075467579192992 [2, 3, 11, 43, 127, 3023, 191039911]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior11 (consPrime prior43 (consPrime prior127 (consPrime prior3023 (consPrime prior191039911 endPrime))))))) (by decide +kernel)

theorem big_prime : Nat.Prime bigPrime :=
  certify (by decide +kernel) 1499855743047925301952442266 [2, 2, 2, 2, 2, 2, 3, 3, 1297, 16879, 208150935158385979]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime prior1297 (consPrime prior16879 (consPrime prior208150935158385979 endPrime))))))))))) (by decide +kernel)

end Certificate

theorem big_divides : bigPrime ∣ (nR - 1) / 2 := by decide +kernel

/-- Include all seventieth roots, the imaginary unit and the two public phases. -/
noncomputable def extendedField : Subfield ℂ := Direct.cyclo (35 * (pR * nR))

private theorem extended_odd : Odd (35 * (pR * nR)) := Nat.odd_iff.mpr (by decide +kernel)

theorem native_le_extended : Tight.nativeField ≤ extendedField :=
  Direct.cyclo_mono (Nat.odd_iff.mpr (by decide +kernel)) extended_odd (dvd_mul_left _ _)

theorem extended_root {z : ℂ} (hz : z^70 = 1) : z ∈ extendedField := by
  apply Direct.cyclo_mem extended_odd
  obtain ⟨k, hk⟩ := (show 70 ∣ 4 * (35 * (pR * nR)) by decide +kernel)
  rw [hk, pow_mul, hz, one_pow]

theorem extended_irreducible :
    Irreducible (Polynomial.cyclotomic bigPrime ↥extendedField) := by
  have hm : 0 < 4 * (35 * (pR * nR)) := by decide +kernel
  have hc : Nat.Coprime (4 * (35 * (pR * nR))) bigPrime := by decide +kernel
  exact Three.coprime_irreducible hm big_prime.pos hc (Complex.isPrimitiveRoot_exp _ hm.ne')

/-- Allow representatives from the enlarged field, including Fourier phases. -/
theorem extended_bound {d : ℕ} (v : P256.E.Point → Fin d → ℂ)
    (hv : ∀ P j, v P j ∈ extendedField) (hn : ∀ P, v P ≠ 0)
    (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q)
    (T : Module.End ℂ (Fin d → ℂ))
    (step : ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (v P) = s • v ((2 : ℕ) • P)) :
    bigPrime ≤ d :=
  fixed_period_bound big_prime big_divides extended_irreducible v hv hn sep T step

/-- In particular, the bound holds over the original coordinate field. -/
theorem big_bound {d : ℕ} (v : P256.E.Point → Fin d → ℂ)
    (hv : ∀ P j, v P j ∈ Tight.nativeField) (hn : ∀ P, v P ≠ 0)
    (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q)
    (T : Module.End ℂ (Fin d → ℂ))
    (step : ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (v P) = s • v ((2 : ℕ) • P)) :
    bigPrime ≤ d :=
  extended_bound v (fun P j => native_le_extended (hv P j)) hn sep T step

#print axioms big_prime
#print axioms big_divides
#print axioms native_le_extended
#print axioms extended_root
#print axioms extended_irreducible
#print axioms extended_bound
#print axioms big_bound

end CompactDualSpectrum.Seventy
