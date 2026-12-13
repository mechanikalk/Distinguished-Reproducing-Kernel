import PrimeTraceGuard
import PrimeTraceP256

/-!
# A composite reproduces both P-256 half-index responses at every depth

The harmonic composition identity descends from characteristic zero to
every residue ring. After the two seeds have answered −2 at the half index,
any further chain of indices gives exactly 2·(−1)^(product of indices).
This statement includes the composite modulus, without a field assumption.
-/

namespace CompactDualSpectrum

open GridComparison

private theorem compInt (x : ℤ) (i j : ℕ) :
    traceFast (traceFast x i) j = traceFast x (i*j) := by
  let φ := Int.castRingHom (AlgebraicClosure ℚ)
  apply (show Function.Injective φ from Int.cast_injective)
  rw [traceFast_map, traceFast_map, traceFast_map, traceFast_comp]

theorem traceFast_comp_mod {n : ℕ} [NeZero n] (x : ZMod n) (i j : ℕ) :
    traceFast (traceFast x i) j = traceFast x (i*j) := by
  let φ := Int.castRingHom (ZMod n)
  have h := congrArg φ (compInt x.val i j)
  rw [traceFast_map, traceFast_map, traceFast_map, show φ (x.val : ℤ) = x by
    simp [φ]] at h
  exact h

private theorem traceFast_neg_two_int (k : ℕ) :
    traceFast (-2 : ℤ) k = 2 * (-1)^k := by
  let φ := Int.castRingHom ℚ
  apply (show Function.Injective φ from Int.cast_injective)
  have he : gaussianPair (-1 : ℚ) = -2 := by norm_num [gaussianPair]
  rw [traceFast_map, map_mul, map_pow, map_neg, map_neg, map_one, map_ofNat, ← he,
    traceFast_pair (by norm_num : (-1 : ℚ) ≠ 0), gaussianPair, ← inv_pow, inv_neg, inv_one]
  ring

theorem traceFast_neg_two {R : Type*} [CommRing R] (k : ℕ) :
    traceFast (-2 : R) k = 2 * (-1)^k := by
  have h := congrArg (Int.castRingHom R) (traceFast_neg_two_int k)
  rw [traceFast_map, map_mul, map_pow, map_neg, map_neg, map_ofNat, map_one] at h
  exact h

/-- All chains, including any finite list chosen adaptively. -/
theorem traceHalf_response {n : ℕ} [NeZero n] {x : ZMod n} {m : ℕ}
    (hx : traceFast x m = -2) (ks : List ℕ) :
    traceFast (ks.foldl traceFast x) m = 2 * (-1)^ks.prod := by
  have h (ys : List ℕ) (a : ZMod n) (k : ℕ) :
      traceFast (ys.foldl traceFast a) k = traceFast a (ys.prod * k) := by
    induction ys generalizing a with
    | nil => simp
    | cons i ys ih => rw [List.foldl_cons, ih, traceFast_comp_mod, List.prod_cons, mul_assoc]
  rw [h, mul_comm, ← traceFast_comp_mod, hx, traceFast_neg_two]

/-- Two seeds observed at the half-index, with no bound on the depth. -/
def traceEcho (n : ℕ) : Prop :=
  ∀ a ∈ [bR.toNat, xR], ∀ ks : List ℕ,
    traceFast (ks.foldl traceFast (a : ZMod n)) ((n-1)/2) = 2 * (-1)^ks.prod

theorem traceEcho_of_guard {n : ℕ} [NeZero n] (hn : n ≠ 2)
    (hb : traceNegativeSeed n bR.toNat = true) (hx : traceNegativeSeed n xR = true)
    (hg : traceGuard n = true) : traceEcho n := by
  obtain ⟨ha, hc⟩ := (traceGuard_active hn hb hx).mp hg
  intro a h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact traceHalf_response ha
  · exact traceHalf_response hc

theorem traceEcho_collision :
    pR.Prime ∧ traceEcho pR ∧ ¬ Nat.Prime 9131401 ∧ traceEcho 9131401 := by
  obtain ⟨_, _, _, hc, hb, hx, hg⟩ := traceGuard_pseudoprime
  haveI : NeZero pR := ⟨p256_field_prime.ne_zero⟩
  refine ⟨p256_field_prime, traceEcho_of_guard (by decide +kernel) ?_ ?_ traceGuard_p256,
    hc, traceEcho_of_guard (by decide) hb hx hg⟩
  · rw [traceNegativeSeed, decide_eq_true_eq]
    exact p256_critical_symbols
  · rw [traceNegativeSeed, decide_eq_true_eq]
    exact p256_generator_symbols

/-- The observations consist of all four Jacobi values and the answer
to every half-period query on either seed. -/
abbrev TraceObservations := (ℤ × ℤ × ℤ × ℤ) × (Bool → List ℕ → Bool)

def traceObservations (n : ℕ) : TraceObservations :=
  ((jacobiSym (bR-2) n, jacobiSym (bR+2) n,
    jacobiSym ((xR : ℤ)-2) n, jacobiSym ((xR : ℤ)+2) n),
   fun chooseX ks =>
    let a := if chooseX then xR else bR.toNat
    decide (traceFast (ks.foldl traceFast (a : ZMod n)) ((n-1)/2) = 2))

theorem traceObservations_equal : traceObservations pR = traceObservations 9131401 := by
  obtain ⟨_, _, _, _, hb, hx, _⟩ := traceGuard_pseudoprime
  rw [traceNegativeSeed, decide_eq_true_eq] at hb hx
  have hb' : jacobiSym (bR-2) 9131401 = -1 ∧ jacobiSym (bR+2) 9131401 = -1 := hb
  obtain ⟨_, he, _, hf⟩ := traceEcho_collision
  apply Prod.ext
  · simp only [traceObservations, p256_critical_symbols.1, p256_critical_symbols.2,
      p256_generator_symbols.1, p256_generator_symbols.2, hb'.1, hb'.2, hx.1, hx.2]
  · funext chooseX ks
    let a := if chooseX then xR else bR.toNat
    have ha : a ∈ [bR.toNat, xR] := by unfold a; split <;> simp
    dsimp only [traceObservations]
    rw [he a ha ks, hf a ha ks]
    rcases Nat.even_or_odd ks.prod with h | h
    · rw [h.neg_one_pow, h.neg_one_pow, mul_one, mul_one]
      simp
    · rw [h.neg_one_pow, h.neg_one_pow, mul_neg_one, mul_neg_one]
      decide +kernel

/-- An arbitrary function of the two response oracles and four signs
cannot decide primality, even if given every chain simultaneously.
Other frequencies and other arithmetic data are outside this statement. -/
theorem traceObservations_insufficient :
    ¬ ∃ f : TraceObservations → Bool,
       ∀ n : ℕ, 4 < n → (f (traceObservations n) = true ↔ n.Prime) := by
  rintro ⟨f, h⟩
  have hp := (h pR (by decide +kernel)).mpr p256_field_prime
  rw [traceObservations_equal] at hp
  exact traceEcho_collision.2.2.1 ((h 9131401 (by decide)).mp hp)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceFast_comp_mod
#print axioms CompactDualSpectrum.traceFast_neg_two
#print axioms CompactDualSpectrum.traceHalf_response
#print axioms CompactDualSpectrum.traceEcho_of_guard
#print axioms CompactDualSpectrum.traceEcho_collision

#print axioms CompactDualSpectrum.traceObservations_equal
#print axioms CompactDualSpectrum.traceObservations_insufficient
