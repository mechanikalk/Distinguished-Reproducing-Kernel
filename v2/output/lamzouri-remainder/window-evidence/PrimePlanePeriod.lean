import PrimeTraceOrder
import PrimeTraceKernel

/-!
# Exact multiplicative order of two modulo the P-256 subgroup order

The list below factors (nR - 1)/2 with multiplicities. Each factor is
certified prime by replaying the relevant private trace certificates
from PrimeTransportOrder. A binary residue check, as in PrimeCurveModes,
proves the return at this exponent and excludes each prime quotient.
-/

namespace CompactDualSpectrum.Plane

open CompactDualSpectrum.GridComparison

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

private theorem prior71 : Nat.Prime 71 :=
  certify (by decide +kernel) 68 [2, 5, 7]
    (consPrime Nat.prime_two (consPrime prior5 (consPrime prior7 endPrime))) (by decide +kernel)

private theorem prior13 : Nat.Prime 13 :=
  certify (by decide +kernel) 9 [2, 2, 3]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three endPrime))) (by decide +kernel)

private theorem prior131 : Nat.Prime 131 :=
  certify (by decide +kernel) 68 [2, 5, 13]
    (consPrime Nat.prime_two (consPrime prior5 (consPrime prior13 endPrime))) (by decide +kernel)

private theorem prior31 : Nat.Prime 31 :=
  certify (by decide +kernel) 24 [2, 3, 5]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior5 endPrime))) (by decide +kernel)

private theorem prior373 : Nat.Prime 373 :=
  certify (by decide +kernel) 189 [2, 2, 3, 31]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior31 endPrime)))) (by decide +kernel)

private theorem prior3407 : Nat.Prime 3407 :=
  certify (by decide +kernel) 1368 [2, 13, 131]
    (consPrime Nat.prime_two (consPrime prior13 (consPrime prior131 endPrime))) (by decide +kernel)

private theorem prior11 : Nat.Prime 11 :=
  certify (by decide +kernel) 8 [2, 5]
    (consPrime Nat.prime_two (consPrime prior5 endPrime)) (by decide +kernel)

private theorem prior727 : Nat.Prime 727 :=
  certify (by decide +kernel) 296 [2, 3, 11, 11]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior11 (consPrime prior11 endPrime)))) (by decide +kernel)

private theorem prior17449 : Nat.Prime 17449 :=
  certify (by decide +kernel) 13724 [2, 2, 2, 3, 727]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior727 endPrime))))) (by decide +kernel)

private theorem prior37 : Nat.Prime 37 :=
  certify (by decide +kernel) 21 [2, 2, 3, 3]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime Nat.prime_three endPrime)))) (by decide +kernel)

private theorem prior43 : Nat.Prime 43 :=
  certify (by decide +kernel) 32 [2, 3, 7]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior7 endPrime))) (by decide +kernel)

private theorem prior9547 : Nat.Prime 9547 :=
  certify (by decide +kernel) 4776 [2, 3, 37, 43]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior37 (consPrime prior43 endPrime)))) (by decide +kernel)

private theorem prior38189 : Nat.Prime 38189 :=
  certify (by decide +kernel) 19097 [2, 2, 9547]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime prior9547 endPrime))) (by decide +kernel)

private theorem prior17 : Nat.Prime 17 :=
  certify (by decide +kernel) 9 [2, 2, 2, 2]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two endPrime)))) (by decide +kernel)

private theorem prior19 : Nat.Prime 19 :=
  certify (by decide +kernel) 12 [2, 3, 3]
    (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime Nat.prime_three endPrime))) (by decide +kernel)

private theorem prior229 : Nat.Prime 229 :=
  certify (by decide +kernel) 197 [2, 2, 3, 19]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior19 endPrime)))) (by decide +kernel)

private theorem prior1201 : Nat.Prime 1201 :=
  certify (by decide +kernel) 557 [2, 2, 2, 2, 3, 5, 5]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior5 (consPrime prior5 endPrime))))))) (by decide +kernel)

private theorem prior9350987 : Nat.Prime 9350987 :=
  certify (by decide +kernel) 4675496 [2, 17, 229, 1201]
    (consPrime Nat.prime_two (consPrime prior17 (consPrime prior229 (consPrime prior1201 endPrime)))) (by decide +kernel)

private theorem prior187019741 : Nat.Prime 187019741 :=
  certify (by decide +kernel) 93509873 [2, 2, 5, 9350987]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime prior5 (consPrime prior9350987 endPrime)))) (by decide +kernel)

private theorem prior29 : Nat.Prime 29 :=
  certify (by decide +kernel) 17 [2, 2, 7]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime prior7 endPrime))) (by decide +kernel)

private theorem prior311 : Nat.Prime 311 :=
  certify (by decide +kernel) 200 [2, 5, 31]
    (consPrime Nat.prime_two (consPrime prior5 (consPrime prior31 endPrime))) (by decide +kernel)

private theorem prior311245691 : Nat.Prime 311245691 :=
  certify (by decide +kernel) 155622848 [2, 5, 7, 17, 29, 29, 311]
    (consPrime Nat.prime_two (consPrime prior5 (consPrime prior7 (consPrime prior17 (consPrime prior29 (consPrime prior29 (consPrime prior311 endPrime))))))) (by decide +kernel)

private theorem prior622491383 : Nat.Prime 622491383 :=
  certify (by decide +kernel) 373494835 [2, 311245691]
    (consPrime Nat.prime_two (consPrime prior311245691 endPrime)) (by decide +kernel)

private theorem prior263 : Nat.Prime 263 :=
  certify (by decide +kernel) 163 [2, 131]
    (consPrime Nat.prime_two (consPrime prior131 endPrime)) (by decide +kernel)

private theorem prior126241 : Nat.Prime 126241 :=
  certify (by decide +kernel) 36076 [2, 2, 2, 2, 2, 3, 5, 263]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior5 (consPrime prior263 endPrime)))))))) (by decide +kernel)

private theorem prior337 : Nat.Prime 337 :=
  certify (by decide +kernel) 246 [2, 2, 2, 2, 3, 7]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior7 endPrime)))))) (by decide +kernel)

private theorem prior104471 : Nat.Prime 104471 :=
  certify (by decide +kernel) 75990 [2, 5, 31, 337]
    (consPrime Nat.prime_two (consPrime prior5 (consPrime prior31 (consPrime prior337 endPrime)))) (by decide +kernel)

private theorem prior3969899 : Nat.Prime 3969899 :=
  certify (by decide +kernel) 1984952 [2, 19, 104471]
    (consPrime Nat.prime_two (consPrime prior19 (consPrime prior104471 endPrime))) (by decide +kernel)

private theorem prior1002328039319 : Nat.Prime 1002328039319 :=
  certify (by decide +kernel) 633049288010 [2, 126241, 3969899]
    (consPrime Nat.prime_two (consPrime prior126241 (consPrime prior3969899 endPrime))) (by decide +kernel)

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

private theorem prior2624747550333869278416773953 : Nat.Prime 2624747550333869278416773953 :=
  certify (by decide +kernel) 1499855743047925301952442266 [2, 2, 2, 2, 2, 2, 3, 3, 1297, 16879, 208150935158385979]
    (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime Nat.prime_three (consPrime prior1297 (consPrime prior16879 (consPrime prior208150935158385979 endPrime))))))))))) (by decide +kernel)

private def periodFactors : List ℕ :=
  [2, 2, 2, 3, 71, 131, 373, 3407, 17449, 38189, 187019741, 622491383, 1002328039319, 2624747550333869278416773953]

private theorem periodFactors_prime : ∀ q ∈ periodFactors, Nat.Prime q :=
  (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_two (consPrime Nat.prime_three (consPrime prior71 (consPrime prior131 (consPrime prior373 (consPrime prior3407 (consPrime prior17449 (consPrime prior38189 (consPrime prior187019741 (consPrime prior622491383 (consPrime prior1002328039319 (consPrime prior2624747550333869278416773953 endPrime))))))))))))))

/-- Modular squaring with a bound on the number of bits in the exponent. -/
private def residue (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, a, e =>
    let w := residue r f (a * a % r) (e / 2)
    if e % 2 = 0 then w else w * a % r

private theorem residue_spec (r f a e : ℕ) (he : e < 2 ^ f) :
    (residue r f a e : ZMod r) = (a : ZMod r) ^ e := by
  induction f generalizing a e with
  | zero =>
    rw [pow_zero] at he
    rw [show e = 0 by omega, residue, pow_zero, Nat.cast_one]
  | succ f ih =>
    rw [pow_succ] at he
    rw [residue]
    split
    · rw [ih _ _ (by omega), ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]
      congr 1
      omega
    · rw [ZMod.natCast_mod, Nat.cast_mul, ih _ _ (by omega), ZMod.natCast_mod, Nat.cast_mul,
        ← sq, ← pow_mul, ← pow_succ]
      congr 1
      omega

private def checkReturns (r t : ℕ) (qs : List ℕ) : Bool :=
  decide (0 < t ∧ t < 2 ^ 256) && (residue r 256 2 t % r == 1 % r) &&
    qs.all (fun p => residue r 256 2 (t / p) % r != 1 % r)

private theorem exact_order {r t : ℕ} {qs : List ℕ}
    (hp : ∀ q ∈ qs, Nat.Prime q) (hprod : qs.prod = t)
    (h : checkReturns r t qs = true) : orderOf (2 : ZMod r) = t := by
  simp only [checkReturns, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne] at h
  have equiv (e : ℕ) (he : e < 2 ^ 256) :
      (2 : ZMod r) ^ e = 1 ↔ residue r 256 2 e % r = 1 % r := by
    rw [← Nat.cast_ofNat (R := ZMod r) (n := 2), ← residue_spec r 256 2 e he,
      ← Nat.cast_one (R := ZMod r), ZMod.natCast_eq_natCast_iff, Nat.ModEq]
  apply orderOf_eq_of_pow_and_pow_div_prime h.1.1.1 ((equiv t h.1.1.2).mpr h.1.2)
  intro p hprime hd he
  have hm := (Nat.primeFactorsList_unique hprod hp).mem_iff.mpr
    ((Nat.mem_primeFactorsList_iff_dvd h.1.1.1.ne' hprime).mpr hd)
  exact h.2 p hm ((equiv _ ((Nat.div_le_self t p).trans_lt h.1.1.2)).mp he)

/-- Exact period of multiplication by two on nonzero residues modulo nR. -/
theorem double_period : orderOf (2 : ZMod nR) = (nR - 1)/2 :=
  exact_order periodFactors_prime (by decide +kernel) (by decide +kernel)

#print axioms double_period

end CompactDualSpectrum.Plane
