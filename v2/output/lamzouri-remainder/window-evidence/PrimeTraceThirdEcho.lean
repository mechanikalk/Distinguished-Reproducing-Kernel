import PrimeTraceEcho
import PrimeTraceEscape

/-!
# Recursive responses at the third index

An initial answer of −1 or 2 determines all further responses at that
index over every residue ring. Over fields, a return at d times the
query index reduces the product of the recursive indices modulo d.
-/

namespace CompactDualSpectrum

/-- Move the query to the beginning of any chain of harmonics. -/
theorem traceFast_foldl_response {n : ℕ} [NeZero n] (a : ZMod n) (m : ℕ) (ks : List ℕ) :
    traceFast (ks.foldl traceFast a) m = traceFast (traceFast a m) ks.prod := by
  have h (ys : List ℕ) (x : ZMod n) :
      traceFast (ys.foldl traceFast x) m = traceFast x (ys.prod * m) := by
    induction ys generalizing x with
    | nil => simp
    | cons i ys ih =>
      rw [List.foldl_cons, ih, traceFast_comp_mod, List.prod_cons, mul_assoc]
  rw [h, mul_comm, traceFast_comp_mod]

/-- A field-valued return at d·m makes all queries at m depend only on
the product of the chosen indices modulo d. A lift to the algebraic
closure handles both split and nonsplit reciprocal pairs. -/
theorem traceFast_periodic_response {K : Type*} [Field K] {a : K} {d m : ℕ}
    (h : traceFast a (d * m) = 2) (ks : List ℕ) :
    traceFast (ks.foldl traceFast a) m = traceFast (traceFast a m) (ks.prod % d) := by
  let φ := algebraMap K (AlgebraicClosure K)
  have hmap (ys : List ℕ) (x : K) : φ (ys.foldl traceFast x) = ys.foldl traceFast (φ x) := by
    induction ys generalizing x with
    | nil => rfl
    | cons i ys ih => rw [List.foldl_cons, List.foldl_cons, ih, traceFast_map]
  obtain ⟨z, hz, he⟩ := gaussianPair_exists (φ a)
  have hm : (z ^ m) ^ d = 1 := by
    have h' := congrArg φ h
    rwa [traceFast_map, map_ofNat, ← he, trace_pair_two_iff hz, mul_comm d m, pow_mul] at h'
  apply φ.injective
  rw [traceFast_map, hmap, traceFast_map, traceFast_map, ← he, traceFast_foldl_pair hz,
    traceFast_pair (pow_ne_zero _ hz), traceFast_pair hz, traceFast_pair (pow_ne_zero _ hz),
    pow_right_comm z ks.prod m, ← pow_eq_pow_mod ks.prod hm]

theorem traceFast_two {R : Type*} [CommRing R] (k : ℕ) : traceFast (2 : R) k = 2 := by
  have h : traceFast (2 : ℤ) k = 2 := by
    let φ := Int.castRingHom ℚ
    apply (show Function.Injective φ from Int.cast_injective)
    have he : gaussianPair (1 : ℚ) = 2 := by norm_num [gaussianPair]
    rw [traceFast_map, map_ofNat, ← he, traceFast_pair one_ne_zero, one_pow]
  simpa only [traceFast_map, map_ofNat] using congrArg (Int.castRingHom R) h

/-- This polynomial identity descends through the integers. In
characteristic three the two displayed values coincide. -/
theorem traceFast_neg_one {R : Type*} [CommRing R] (k : ℕ) :
    traceFast (-1 : R) k = if 3 ∣ k then 2 else -1 := by
  have h : traceFast (-1 : ℤ) k = if 3 ∣ k then 2 else -1 := by
    let φ := Int.castRingHom (AlgebraicClosure ℚ)
    apply (show Function.Injective φ from Int.cast_injective)
    obtain ⟨z, hz, he⟩ := gaussianPair_exists (-1 : AlgebraicClosure ℚ)
    have h3 : z ^ 3 = 1 := by
      rw [← trace_pair_two_iff hz, traceFast_pair hz, ← cubicTrace_pair hz, he, cubicTrace]
      norm_num
    rw [traceFast_map, map_neg, map_one, ← he, traceFast_pair hz, pow_eq_pow_mod k h3]
    split
    · next hd =>
      rw [Nat.mod_eq_zero_of_dvd hd, pow_zero, map_ofNat, gaussianPair, inv_one,
        one_add_one_eq_two]
    · next hd =>
      rw [map_neg, map_one]
      rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with hk | hk
      · rw [hk, pow_one, he]
      · rw [hk, ← secondTrace_pair hz, he, secondTrace]
        norm_num
  simpa only [traceFast_map, apply_ite (Int.castRingHom R), map_neg, map_one, map_ofNat]
    using congrArg (Int.castRingHom R) h

/-- At any index with initial response −1 or 2, no further choice of
harmonics can introduce another value. This includes composite moduli. -/
theorem traceThird_response {n : ℕ} [NeZero n] {a : ZMod n} {m : ℕ}
    (ha : traceFast a m = -1 ∨ traceFast a m = 2) (ks : List ℕ) :
    traceFast (ks.foldl traceFast a) m =
      if 3 ∣ ks.prod ∨ traceFast a m = 2 then 2 else -1 := by
  rw [traceFast_foldl_response]
  rcases ha with h | h
  · rw [h, traceFast_neg_one]
    by_cases he : (-1 : ZMod n) = 2 <;> simp [he]
  · rw [h, traceFast_two, if_pos (Or.inr rfl)]

namespace GridComparison

/-- At the third index the abscissa always returns 2. The curve
parameter returns 2 precisely when a factor of three has entered. -/
theorem p256_third_echo (ks : List ℕ) :
    traceFast (ks.foldl traceFast (xR : ZMod pR)) ((pR - 1) / 3) = 2 ∧
    traceFast (ks.foldl traceFast (bR : ZMod pR)) ((pR - 1) / 3) =
      if 3 ∣ ks.prod then 2 else -1 := by
  haveI : NeZero pR := ⟨p256_field_prime.ne_zero⟩
  rw [traceFast_foldl_response, traceFast_foldl_response, p256_third_contrast.1,
    p256_third_contrast.2, traceFast_two, traceFast_neg_one]
  exact ⟨rfl, rfl⟩

theorem p256_third_same_iff (ks : List ℕ) :
    traceFast (ks.foldl traceFast (xR : ZMod pR)) ((pR - 1) / 3) =
      traceFast (ks.foldl traceFast (bR : ZMod pR)) ((pR - 1) / 3) ↔ 3 ∣ ks.prod := by
  rw [(p256_third_echo ks).1, (p256_third_echo ks).2]
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (by decide +kernel) (by assumption)

end GridComparison

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceFast_foldl_response
#print axioms CompactDualSpectrum.traceFast_periodic_response
#print axioms CompactDualSpectrum.traceFast_two
#print axioms CompactDualSpectrum.traceFast_neg_one
#print axioms CompactDualSpectrum.traceThird_response
#print axioms CompactDualSpectrum.GridComparison.p256_third_echo
#print axioms CompactDualSpectrum.GridComparison.p256_third_same_iff
