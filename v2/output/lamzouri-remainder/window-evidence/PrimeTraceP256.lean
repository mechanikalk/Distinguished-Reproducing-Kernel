import PrimeTraceOrder
import PrimeTraceKernel

/-!
# A recursive harmonic certificate for the P-256 field modulus

Each line supplies a seed and the factorization of the preceding integer.
The prime proofs for all factors are reused from earlier lines. The two
large identities at the root use the supplied coefficient and abscissa.
All arithmetic is reduced by the Lean kernel.
-/

namespace CompactDualSpectrum.GridComparison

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
  certify (by decide +kernel) 4 [2, 5]
    (consPrime Nat.prime_two (consPrime prior5 endPrime)) (by decide +kernel)

private theorem prior13 : Nat.Prime 13 :=
  certify (by decide +kernel) 4 [2, 2, 3]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three endPrime))) (by decide +kernel)

private theorem prior17 : Nat.Prime 17 :=
  certify (by decide +kernel) 5 [2, 2, 2, 2]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two endPrime)))) (by decide +kernel)

private theorem prior23 : Nat.Prime 23 :=
  certify (by decide +kernel) 9 [2, 11]
    (consPrime Nat.prime_two (consPrime prior11 endPrime)) (by decide +kernel)

private theorem prior43 : Nat.Prime 43 :=
  certify (by decide +kernel) 5 [2, 3, 7]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior7 endPrime))) (by decide +kernel)

private theorem prior53 : Nat.Prime 53 :=
  certify (by decide +kernel) 10 [2, 2, 13]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime prior13 endPrime))) (by decide +kernel)

private theorem prior107 : Nat.Prime 107 :=
  certify (by decide +kernel) 4 [2, 53]
    (consPrime Nat.prime_two (consPrime prior53 endPrime)) (by decide +kernel)

private theorem prior157 : Nat.Prime 157 :=
  certify (by decide +kernel) 4 [2, 2, 3, 13]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior13 endPrime)))) (by decide +kernel)

private theorem prior173 : Nat.Prime 173 :=
  certify (by decide +kernel) 5 [2, 2, 43]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime prior43 endPrime))) (by decide +kernel)

private theorem prior181 : Nat.Prime 181 :=
  certify (by decide +kernel) 8 [2, 2, 3, 3, 5]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime prior5 endPrime))))) (by decide +kernel)

private theorem prior197 : Nat.Prime 197 :=
  certify (by decide +kernel) 10 [2, 2, 7, 7]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime prior7 (consPrime prior7 endPrime)))) (by decide +kernel)

private theorem prior241 : Nat.Prime 241 :=
  certify (by decide +kernel) 9 [2, 2, 2, 2, 3, 5]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior5 endPrime)))))) (by decide +kernel)

private theorem prior257 : Nat.Prime 257 :=
  certify (by decide +kernel) 5 [2, 2, 2, 2, 2, 2, 2, 2]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two endPrime)))))))) (by decide +kernel)

private theorem prior313 : Nat.Prime 313 :=
  certify (by decide +kernel) 12 [2, 2, 2, 3, 13]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior13 endPrime))))) (by decide +kernel)

private theorem prior641 : Nat.Prime 641 :=
  certify (by decide +kernel) 17 [2, 2, 2, 2, 2, 2, 2, 5]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime prior5 endPrime)))))))) (by decide +kernel)

private theorem prior661 : Nat.Prime 661 :=
  certify (by decide +kernel) 20 [2, 2, 3, 5, 11]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior5 (consPrime prior11 endPrime))))) (by decide +kernel)

private theorem prior727 : Nat.Prime 727 :=
  certify (by decide +kernel) 8 [2, 3, 11, 11]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior11 (consPrime prior11 endPrime)))) (by decide +kernel)

private theorem prior757 : Nat.Prime 757 :=
  certify (by decide +kernel) 20 [2, 2, 3, 3, 3, 7]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime prior7 endPrime)))))) (by decide +kernel)

private theorem prior919 : Nat.Prime 919 :=
  certify (by decide +kernel) 5 [2, 3, 3, 3, 17]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime prior17 endPrime))))) (by decide +kernel)

private theorem prior1087 : Nat.Prime 1087 :=
  certify (by decide +kernel) 5 [2, 3, 181]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior181 endPrime))) (by decide +kernel)

private theorem prior1531 : Nat.Prime 1531 :=
  certify (by decide +kernel) 17 [2, 3, 3, 5, 17]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime prior5 (consPrime prior17 endPrime))))) (by decide +kernel)

private theorem prior2411 : Nat.Prime 2411 :=
  certify (by decide +kernel) 8 [2, 5, 241]
    (consPrime Nat.prime_two (consPrime prior5 (consPrime prior241 endPrime))) (by decide +kernel)

private theorem prior3677 : Nat.Prime 3677 :=
  certify (by decide +kernel) 10 [2, 2, 919]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime prior919 endPrime))) (by decide +kernel)

private theorem prior3769 : Nat.Prime 3769 :=
  certify (by decide +kernel) 9 [2, 2, 2, 3, 157]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior157 endPrime))))) (by decide +kernel)

private theorem prior4349 : Nat.Prime 4349 :=
  certify (by decide +kernel) 10 [2, 2, 1087]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime prior1087 endPrime))) (by decide +kernel)

private theorem prior17449 : Nat.Prime 17449 :=
  certify (by decide +kernel) 19 [2, 2, 2, 3, 727]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior727 endPrime))))) (by decide +kernel)

private theorem prior18169 : Nat.Prime 18169 :=
  certify (by decide +kernel) 24 [2, 2, 2, 3, 757]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior757 endPrime))))) (by decide +kernel)

private theorem prior65537 : Nat.Prime 65537 :=
  certify (by decide +kernel) 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two endPrime)))))))))))))))) (by decide +kernel)

private theorem prior78283 : Nat.Prime 78283 :=
  certify (by decide +kernel) 5 [2, 3, 3, 4349]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime prior4349 endPrime)))) (by decide +kernel)

private theorem prior490463 : Nat.Prime 490463 :=
  certify (by decide +kernel) 12 [2, 7, 53, 661]
    (consPrime Nat.prime_two (consPrime prior7 (consPrime prior53 (consPrime prior661 endPrime)))) (by decide +kernel)

private theorem prior704251 : Nat.Prime 704251 :=
  certify (by decide +kernel) 17 [2, 3, 3, 5, 5, 5, 313]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime prior5 (consPrime prior5 (consPrime prior5 (consPrime prior313 endPrime))))))) (by decide +kernel)

private theorem prior6700417 : Nat.Prime 6700417 :=
  certify (by decide +kernel) 12 [2, 2, 2, 2, 2, 2, 2, 3, 17449]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior17449 endPrime))))))))) (by decide +kernel)

private theorem prior204061199 : Nat.Prime 204061199 :=
  certify (by decide +kernel) 31 [2, 11, 23, 107, 3769]
    (consPrime Nat.prime_two (consPrime prior11 (consPrime prior23 (consPrime prior107 (consPrime prior3769 endPrime))))) (by decide +kernel)

private theorem prior34282281433 : Nat.Prime 34282281433 :=
  certify (by decide +kernel) 17 [2, 2, 2, 3, 7, 204061199]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior7 (consPrime prior204061199 endPrime)))))) (by decide +kernel)

private theorem prior66417393611 : Nat.Prime 66417393611 :=
  certify (by decide +kernel) 4 [2, 5, 53, 173, 197, 3677]
    (consPrime Nat.prime_two (consPrime prior5 (consPrime prior53 (consPrime prior173 (consPrime prior197 (consPrime prior3677 endPrime)))))) (by decide +kernel)

private theorem prior11290956913871 : Nat.Prime 11290956913871 :=
  certify (by decide +kernel) 41 [2, 5, 17, 66417393611]
    (consPrime Nat.prime_two (consPrime prior5 (consPrime prior17 (consPrime prior66417393611 endPrime)))) (by decide +kernel)

private theorem prior46076956964474543 : Nat.Prime 46076956964474543 :=
  certify (by decide +kernel) 12 [2, 23, 18169, 78283, 704251]
    (consPrime Nat.prime_two (consPrime prior23 (consPrime prior18169 (consPrime prior78283 (consPrime prior704251 endPrime))))) (by decide +kernel)

private theorem prior774023187263532362759620327192479577272145303 : Nat.Prime 774023187263532362759620327192479577272145303 :=
  certify (by decide +kernel) 5 [2, 3, 3, 2411, 34282281433, 11290956913871, 46076956964474543]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime prior2411 (consPrime prior34282281433 (consPrime prior11290956913871 (consPrime prior46076956964474543 endPrime))))))) (by decide +kernel)

private theorem prior835945042244614951780389953367877943453916927241 : Nat.Prime 835945042244614951780389953367877943453916927241 :=
  certify (by decide +kernel) 21 [2, 2, 2, 3, 3, 3, 5, 774023187263532362759620327192479577272145303]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime prior5 (consPrime prior774023187263532362759620327192479577272145303 endPrime)))))))) (by decide +kernel)

def traceFactorsB : List ℕ :=
  [2, 3, 5, 5, 17, 257, 641, 1531, 65537, 490463, 6700417, 835945042244614951780389953367877943453916927241]

theorem traceFactorsB_prime : ∀ q ∈ traceFactorsB, Nat.Prime q :=
  (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior5 (consPrime prior5 (consPrime prior17 (consPrime prior257 (consPrime prior641 (consPrime prior1531 (consPrime prior65537 (consPrime prior490463 (consPrime prior6700417 (consPrime prior835945042244614951780389953367877943453916927241 endPrime))))))))))))

theorem p256_orderCheck_B : traceOrderCheck pR bR.toNat (pR - 1) traceFactorsB = true := by
  decide +kernel

def traceFactorsX : List ℕ :=
  [2, 5, 5, 17, 257, 641, 1531, 65537, 490463, 6700417, 835945042244614951780389953367877943453916927241]

theorem traceFactorsX_prime : ∀ q ∈ traceFactorsX, Nat.Prime q :=
  (consPrime Nat.prime_two (consPrime prior5 (consPrime prior5 (consPrime prior17 (consPrime prior257 (consPrime prior641 (consPrime prior1531 (consPrime prior65537 (consPrime prior490463 (consPrime prior6700417 (consPrime prior835945042244614951780389953367877943453916927241 endPrime)))))))))))

theorem p256_orderCheck_X : traceOrderCheck pR xR ((pR - 1)/3) traceFactorsX = true := by
  decide +kernel

/-- This concerns the field modulus. It is independent of the point order. -/
theorem p256_field_prime : pR.Prime :=
  certify (by decide +kernel) bR.toNat traceFactorsB traceFactorsB_prime p256_orderCheck_B

/-- A frequency that separates the seeds despite both quadratic signs matching. -/
theorem p256_third_contrast :
    traceFast (xR : ZMod pR) ((pR-1)/3) = 2 ∧
    traceFast (bR : ZMod pR) ((pR-1)/3) = -1 := by
  constructor <;> decide +kernel

end CompactDualSpectrum.GridComparison

#print axioms CompactDualSpectrum.GridComparison.p256_orderCheck_B
#print axioms CompactDualSpectrum.GridComparison.p256_orderCheck_X
#print axioms CompactDualSpectrum.GridComparison.p256_field_prime
#print axioms CompactDualSpectrum.GridComparison.p256_third_contrast
