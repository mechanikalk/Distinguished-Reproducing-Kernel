import PrimePairedStage

/-!
# Two primes on the same compact Fourier grid

For one fixed primitive root, the distinguished initial phase is the
same for both sequences. An exact match of sequences is equivalent to
one congruence. A power congruence permits a change in the iteration rate.
-/

namespace CompactDualSpectrum.GridComparison

open PrimeChart

noncomputable def response (z : ℂ) (m j : ℕ) := modeResponse (z ^ (m ^ j))

theorem reindex_iff {z : ℂ} {r : ℕ} (hr : 1 < r) (hz : IsPrimitiveRoot z r)
    (a b d : ℕ) :
    (∀ j : ℕ, response z a j = response z b (d * j)) ↔ a ≡ b ^ d [MOD r] := by
  have hnorm := hz.norm'_eq_one (by omega)
  have key (x y : ℕ) : modeResponse (z ^ x) = modeResponse (z ^ y) ↔ x ≡ y [MOD r] := by
    rw [modeResponse_inj (by rw [norm_pow, hnorm, one_pow]) (by rw [norm_pow, hnorm, one_pow]),
      (hz.isOfFinOrder (by omega)).pow_eq_pow_iff_modEq, ← hz.eq_orderOf]
  constructor
  · intro h
    simpa using (key _ _).mp (h 1)
  · intro h j
    apply (key _ _).mpr
    rw [pow_mul]
    exact h.pow j

theorem same_iff {z : ℂ} {r : ℕ} (hr : 1 < r) (hz : IsPrimitiveRoot z r)
    (a b : ℕ) :
    (∀ j : ℕ, response z a j = response z b j) ↔ a ≡ b [MOD r] := by
  simpa only [one_mul, pow_one] using reindex_iff hr hz a b 1

theorem return_iff {z : ℂ} {r a T : ℕ} (hr : 1 < r) (hz : IsPrimitiveRoot z r)
    (hc : a.Coprime r) (ht : orderOf (a : ZMod r) = T) (i j : ℕ) :
    response z a i = response z a j ↔ i ≡ j [MOD T] := by
  have hnorm := hz.norm'_eq_one (by omega)
  rw [response, response, modeResponse_inj (by rw [norm_pow, hnorm, one_pow])
    (by rw [norm_pow, hnorm, one_pow]), frequency_orbit_eq_iff hr hc hz, ht]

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

private def passes (a r t : ℕ) : Bool :=
  decide (0 < t ∧ t < 2 ^ 24) && (residue r 24 a t % r == 1 % r) &&
    t.primeFactorsList.all (fun p => residue r 24 a (t / p) % r != 1 % r)

private theorem exact_order {a r t : ℕ} (h : passes a r t = true) :
    orderOf (a : ZMod r) = t := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne] at h
  have equiv (e : ℕ) (he : e < 2 ^ 24) :
      (a : ZMod r) ^ e = 1 ↔ residue r 24 a e % r = 1 % r := by
    rw [← residue_spec r 24 a e he, ← Nat.cast_one (R := ZMod r),
      ZMod.natCast_eq_natCast_iff, Nat.ModEq]
  apply orderOf_eq_of_pow_and_pow_div_prime h.1.1.1 ((equiv t h.1.1.2).mpr h.1.2)
  intro p hp hd he
  exact h.2 p ((Nat.mem_primeFactorsList h.1.1.1.ne').mpr ⟨hp, hd⟩)
    ((equiv _ ((Nat.div_le_self t p).trans_lt h.1.1.2)).mp he)

/- The SEC 2 v2, §§2.4.1–2.4.2 field moduli and generator orders.
R denotes P-256 (secp256r1), K denotes secp256k1. -/
def pR : ℕ := 115792089210356248762697446949407573530086143415290314195533631308867097853951
def pK : ℕ := 115792089237316195423570985008687907853269984665640564039457584007908834671663
def nR : ℕ := 115792089210356248762697446949407573529996955224135760342422259061068512044369
def nK : ℕ := 115792089237316195423570985008687907852837564279074904382605163141518161494337

/-- On the grid r = 31, all four sequences can be read off one orbit. -/
theorem four_on_one_grid {z : ℂ} (hz : IsPrimitiveRoot z 31) :
    (∀ j, response z pK j = response z pR (13 * j)) ∧
    (∀ j, response z nR j = response z pR (16 * j)) ∧
    (∀ j, response z nK j = response z pR (16 * j)) ∧
    (∀ i j, response z pR i = response z pR j ↔ i ≡ j [MOD 30]) := by
  exact ⟨(reindex_iff (by decide) hz _ _ _).mpr (by decide +kernel),
    (reindex_iff (by decide) hz _ _ _).mpr (by decide +kernel),
    (reindex_iff (by decide) hz _ _ _).mpr (by decide +kernel),
    return_iff (by decide) hz (by decide +kernel) (exact_order (by decide +kernel))⟩

/-- Both field multipliers have period 82. Reindexing by 81 reverses time. -/
theorem reversed_fields {z : ℂ} (hz : IsPrimitiveRoot z 83) :
    (∀ j, response z pK j = response z pR (81 * j)) ∧
    (∀ i j, response z pR i = response z pR j ↔ i ≡ j [MOD 82]) ∧
    (∀ i j, response z pK i = response z pK j ↔ i ≡ j [MOD 82]) := by
  refine ⟨(reindex_iff (by decide) hz _ _ _).mpr ?_,
    return_iff (by decide) hz (by decide +kernel) (exact_order (by decide +kernel)),
    return_iff (by decide) hz (by decide +kernel) (exact_order (by decide +kernel))⟩
  exact (show pK ≡ 47 ^ 81 [MOD 83] by decide +kernel).trans
    ((show 47 ≡ pR [MOD 83] by decide +kernel).pow 81)

/-- P-256 takes every third term of the secp256k1 field sequence. -/
theorem third_step_fields {z : ℂ} (hz : IsPrimitiveRoot z 219757) :
    (∀ j, response z pR j = response z pK (3 * j)) ∧
    (∀ i j, response z pR i = response z pR j ↔ i ≡ j [MOD 73252]) ∧
    (∀ i j, response z pK i = response z pK j ↔ i ≡ j [MOD 219756]) := by
  exact ⟨(reindex_iff (by decide) hz _ _ _).mpr (by decide +kernel),
    return_iff (by decide) hz (by decide +kernel) (exact_order (by decide +kernel)),
    return_iff (by decide) hz (by decide +kernel) (exact_order (by decide +kernel))⟩

/-- The P-256 group order and secp256k1 field modulus agree on this grid. -/
theorem cross_pair {z : ℂ} (hz : IsPrimitiveRoot z 134369) :
    (∀ j, response z nR j = response z pK j) ∧
    (∀ i j, response z nR i = response z pK j ↔ i ≡ j [MOD 134368]) := by
  have h := (same_iff (by decide) hz nR pK).mpr (by decide +kernel)
  refine ⟨h, fun i j => ?_⟩
  rw [h i]
  exact return_iff (by decide) hz (by decide +kernel) (exact_order (by decide +kernel)) i j

/-- The two group orders agree on this grid of size 1279 times 1901. -/
theorem equal_group_order_modes {z : ℂ} (hz : IsPrimitiveRoot z 2431379) :
    (∀ j, response z nR j = response z nK j) ∧
    (∀ i j, response z nR i = response z nK j ↔ i ≡ j [MOD 1214100]) := by
  have h := (same_iff (by decide) hz nR nK).mpr (by decide +kernel)
  refine ⟨h, fun i j => ?_⟩
  rw [h i]
  exact return_iff (by decide) hz (by decide +kernel) (exact_order (by decide +kernel)) i j

/-- A different grid distinguishes the fields already at the first step. -/
theorem separating_grid {z : ℂ} (hz : IsPrimitiveRoot z 65537) :
    (∀ i j, response z pR i = response z pR j) ∧
    (∀ i j, response z pK i = response z pK j ↔ i ≡ j [MOD 32768]) := by
  have h : orderOf (pR : ZMod 65537) = 1 := exact_order (by decide +kernel)
  refine ⟨fun i j => (return_iff (by decide) hz (by decide +kernel) h i j).mpr ?_,
    return_iff (by decide) hz (by decide +kernel) (exact_order (by decide +kernel))⟩
  unfold Nat.ModEq
  omega

/-- Passing a shifted polynomial identity by itself cannot separate primes. -/
theorem shifts_pass_for_both {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (r a : ℕ) :
    cyclicShiftLaw p r a ∧ cyclicShiftLaw q r a :=
  ⟨cyclicShiftLaw_of_prime hp r a, cyclicShiftLaw_of_prime hq r a⟩

end CompactDualSpectrum.GridComparison

#print axioms CompactDualSpectrum.GridComparison.reindex_iff
#print axioms CompactDualSpectrum.GridComparison.same_iff
#print axioms CompactDualSpectrum.GridComparison.return_iff
#print axioms CompactDualSpectrum.GridComparison.four_on_one_grid
#print axioms CompactDualSpectrum.GridComparison.reversed_fields
#print axioms CompactDualSpectrum.GridComparison.third_step_fields
#print axioms CompactDualSpectrum.GridComparison.cross_pair
#print axioms CompactDualSpectrum.GridComparison.equal_group_order_modes
#print axioms CompactDualSpectrum.GridComparison.separating_grid
#print axioms CompactDualSpectrum.GridComparison.shifts_pass_for_both
