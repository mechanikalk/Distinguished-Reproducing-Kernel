import PrimeCubicModes
import PrimeCubicSeedCount

/-!
# The second harmonic of the reciprocal cubic

The second harmonic on a pair sum is the trace of the squared mode.
It commutes with tripling, so one modular orbit suffices. Over a field
the second harmonic combines the two signs at the critical points.
Over a composite modulus those signs can differ between factors.
-/

namespace CompactDualSpectrum

def secondTrace {R : Type*} [CommRing R] (x : R) := x ^ 2 - 2

theorem secondTrace_pair {K : Type*} [Field K] {z : K} (hz : z ≠ 0) :
    secondTrace (gaussianPair z) = gaussianPair (z ^ 2) := by
  unfold secondTrace gaussianPair
  field_simp
  ring

theorem secondTrace_cubicTrace {R : Type*} [CommRing R] (x : R) :
    secondTrace (cubicTrace x) = cubicTrace (secondTrace x) := by
  unfold secondTrace cubicTrace
  ring

/-- At a point of the short cubic with coefficient -3, the ordinate and
the constant term determine the sixth reciprocal mode. -/
theorem secondTrace_short_curve {R : Type*} [CommRing R] (x y b : R)
    (h : y ^ 2 = x ^ 3 - 3 * x + b) :
    cubicTrace (secondTrace x) = (y ^ 2 - b) ^ 2 - 2 := by
  rw [← secondTrace_cubicTrace, h, add_sub_cancel_right]
  rfl

def secondSeed (n x : ℕ) : ℕ := (secondTrace (x : ZMod n)).val

/-- Precomposing the seed and postcomposing the iterate give the same trace. -/
theorem cubicMode_second (n x k : ℕ) [NeZero n] :
    cubicMode n (secondSeed n x) k = secondTrace (cubicMode n x k) := by
  induction k with
  | zero => rw [cubicMode, cubicMode, secondSeed, ZMod.natCast_zmod_val]
  | succ k ih => rw [cubicMode, cubicMode, ih, secondTrace_cubicTrace]

theorem secondTrace_neg_one_iff {K : Type*} [Field K] (v : K) :
    secondTrace v = -1 ↔ v = 1 ∨ v = -1 := by
  rw [secondTrace, sub_eq_iff_eq_add, ← sq_eq_sq_iff_eq_or_eq_neg]
  ring_nf

/-- The aggregate gcd has already recorded every simultaneous hit. -/
theorem cubicMode_second_hit_iff (n x k : ℕ) [NeZero n] :
    cubicMode n (secondSeed n x) k = -1 ↔ cubicFactor n x k = n := by
  rw [cubicMode_second, cubicFactor, Nat.gcd_eq_left_iff_dvd, ← ZMod.natCast_eq_zero_iff,
    ZMod.natCast_zmod_val, secondTrace, sub_eq_iff_eq_add, sub_eq_zero]
  ring_nf

/-- If neither sign holds globally, separating the signs gives a proper factor. -/
theorem secondTrace_mixed_factor {n : ℕ} [NeZero n] {v : ZMod n}
    (h : secondTrace v = -1) (hp : v ≠ 1) (hm : v ≠ -1) :
    1 < Nat.gcd n (v - 1).val ∧ Nat.gcd n (v - 1).val < n := by
  constructor
  · have hpos := Nat.gcd_pos_of_pos_left (v - 1).val (NeZero.pos n)
    by_contra! hle
    have he : Nat.gcd n (v - 1).val = 1 := by omega
    have hu : IsUnit (v - 1) := by
      have hc : (v - 1).val.Coprime n := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, he]
      simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime _ _).mpr hc
    have hz : (v - 1) * (v + 1) = 0 := by
      unfold secondTrace at h
      linear_combination h
    exact hm (eq_neg_of_add_eq_zero_left (hu.mul_right_eq_zero.mp hz))
  · apply lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left _ _))
    rw [Ne, Nat.gcd_eq_left_iff_dvd, ← ZMod.natCast_eq_zero_iff,
      ZMod.natCast_zmod_val, sub_eq_zero]
    exact hp

/-- The two CRT signs of 18 are +1 modulo 17 and -1 modulo 19. -/
theorem secondTrace_mixed_example :
    cubicMode 323 3 1 = 18 ∧ cubicMode 323 (secondSeed 323 3) 1 = -1 ∧
    cubicFactor 323 3 1 = 323 ∧ Nat.gcd 323 (cubicMode 323 3 1 - 1).val = 17 ∧
    Nat.gcd 323 (cubicMode 323 3 1 + 1).val = 19 := by decide +kernel

private theorem cubicMode_neg (n x k : ℕ) [NeZero n] :
    cubicMode n (-(x : ZMod n)).val k = -cubicMode n x k := by
  induction k with
  | zero => rw [cubicMode, cubicMode, ZMod.natCast_zmod_val]
  | succ k ih =>
    rw [cubicMode, cubicMode, ih]
    unfold cubicTrace
    ring

private theorem cubic_sign_counts (n k : ℕ) [NeZero n] :
    ((Finset.range n).filter fun x => cubicMode n x k = 1).card =
      ((Finset.range n).filter fun x => cubicMode n x k = -1).card := by
  let r (x : ℕ) := (-(x : ZMod n)).val
  have hr (x) : cubicMode n (r x) k = -cubicMode n x k := cubicMode_neg n x k
  have hrr (x) (hx : x ∈ Finset.range n) : r (r x) = x := by
    unfold r
    rw [ZMod.natCast_zmod_val, neg_neg, ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)]
  refine Finset.card_bij' (fun x _ => r x) (fun x _ => r x) ?_ ?_
    (fun x hx => hrr x (Finset.mem_filter.mp hx).1) (fun x hx => hrr x (Finset.mem_filter.mp hx).1)
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [hr, (Finset.mem_filter.mp hx).2]
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [hr, (Finset.mem_filter.mp hx).2, neg_neg]

/-- Over an odd prime, counting original seeds before the second harmonic
gives twice the number of hits. Opposite seeds share a transformed seed. -/
theorem cubic_second_count {n k : ℕ} (hp : n.Prime) (h2 : n ≠ 2) :
    ((Finset.range n).filter fun x => cubicMode n (secondSeed n x) k = -1).card =
      2 * ((Finset.range n).filter fun x => cubicMode n x k = -1).card := by
  haveI : Fact n.Prime := ⟨hp⟩
  haveI : Fact (2 < n) := ⟨lt_of_le_of_ne hp.two_le h2.symm⟩
  simp_rw [cubicMode_second, secondTrace_neg_one_iff]
  rw [Finset.filter_or, Finset.card_union_of_disjoint, cubic_sign_counts, two_mul]
  apply Finset.disjoint_left.mpr
  intro x hpos hneg
  exact CharP.neg_one_ne_one (ZMod n) n
    ((Finset.mem_filter.mp hneg).2.symm.trans (Finset.mem_filter.mp hpos).2)

/-- The extra sign doubles the count on precisely the same admissible levels. -/
theorem cubic_second_count_eq {n k : ℕ} (hp : n.Prime) (h2 : n ≠ 2) (h3 : n ≠ 3) :
    ((Finset.range n).filter fun x => cubicMode n (secondSeed n x) k = -1).card =
      if 3 ^ (k + 1) ∣ n - 1 ∨ 3 ^ (k + 1) ∣ n + 1 then 2 * 3 ^ k else 0 := by
  rw [cubic_second_count hp h2, cubic_seed_count_eq hp h3]
  split <;> simp

end CompactDualSpectrum

#print axioms CompactDualSpectrum.secondTrace_pair
#print axioms CompactDualSpectrum.secondTrace_cubicTrace
#print axioms CompactDualSpectrum.secondTrace_short_curve
#print axioms CompactDualSpectrum.cubicMode_second
#print axioms CompactDualSpectrum.secondTrace_neg_one_iff
#print axioms CompactDualSpectrum.cubicMode_second_hit_iff
#print axioms CompactDualSpectrum.secondTrace_mixed_factor
#print axioms CompactDualSpectrum.secondTrace_mixed_example
#print axioms CompactDualSpectrum.cubic_second_count
#print axioms CompactDualSpectrum.cubic_second_count_eq
