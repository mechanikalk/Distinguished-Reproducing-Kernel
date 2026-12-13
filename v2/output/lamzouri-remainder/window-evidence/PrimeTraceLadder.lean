import PrimeCubicHarmonic
import PrimeCubicCertificate

/-!
# Binary evaluation of adjacent reciprocal traces

For x = z + z⁻¹, keep Dₖ(x) = zᵏ + z⁻ᵏ together with Dₖ₊₁(x).
One product gives the odd trace D₂ₖ₊₁. Only one of the even neighbours
is needed, so each further bit requires one additional square.
The executable recurrence uses ring operations, including over ZMod n
when n is composite. The counter counts ring multiplications.
-/

namespace CompactDualSpectrum

private def traceSquare {R : Type*} [CommRing R] (x : R) : R := x * x - 2

/-- Adjacent traces and the number of products used to obtain them. -/
def traceLadder {R : Type*} [CommRing R] (x : R) (k : ℕ) : (R × R) × ℕ :=
  if k = 0 then ((2, x), 0)
  else if k = 1 then ((x, traceSquare x), 1)
  else
    let prev := traceLadder x (k / 2)
    let u := prev.1.1
    let v := prev.1.2
    let odd := u * v - x
    if k % 2 = 0 then ((traceSquare u, odd), prev.2 + 2)
    else ((odd, traceSquare v), prev.2 + 2)
termination_by k
decreasing_by omega

def traceFast {R : Type*} [CommRing R] (x : R) (k : ℕ) : R := (traceLadder x k).1.1

def traceFastProducts {R : Type*} [CommRing R] (x : R) (k : ℕ) : ℕ := (traceLadder x k).2

private theorem traceSquare_pair {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (m : ℕ) :
    traceSquare (gaussianPair (z ^ m)) = gaussianPair (z ^ (m * 2)) := by
  rw [pow_mul, ← secondTrace_pair (pow_ne_zero m hz), secondTrace, traceSquare, sq]

private theorem traceOdd_pair {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (m : ℕ) :
    gaussianPair (z ^ m) * gaussianPair (z ^ (m + 1)) - gaussianPair z =
      gaussianPair (z ^ (m * 2 + 1)) := by
  have h (u : K) (hu : u ≠ 0) :
      gaussianPair u * gaussianPair (u * z) - gaussianPair z = gaussianPair (u ^ 2 * z) := by
    unfold gaussianPair
    field_simp
    ring
  rw [pow_succ z m, pow_succ z (m * 2), pow_mul]
  exact h _ (pow_ne_zero m hz)

/-- Both entries have the intended frequencies, including at zero. -/
theorem traceLadder_pair {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (k : ℕ) :
    (traceLadder (gaussianPair z) k).1 =
      (gaussianPair (z ^ k), gaussianPair (z ^ (k + 1))) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [traceLadder]
    split
    · subst k
      simp [gaussianPair, one_add_one_eq_two]
    split
    · subst k
      rw [pow_one, show 1 + 1 = 2 from rfl, ← secondTrace_pair hz, secondTrace, traceSquare, sq]
    have hh := ih (k / 2) (by omega)
    dsimp only
    split <;> simp only [hh, traceSquare_pair hz, traceOdd_pair hz]
    · rw [show k / 2 * 2 = k by omega]
    · rw [show k / 2 * 2 + 1 = k by omega, show (k / 2 + 1) * 2 = k + 1 by omega]

theorem traceFast_pair {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (k : ℕ) :
    traceFast (gaussianPair z) k = gaussianPair (z ^ k) := by
  rw [traceFast, traceLadder_pair hz]

private theorem traceLadder_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : R) (k : ℕ) :
    φ (traceLadder x k).1.1 = (traceLadder (φ x) k).1.1 ∧
    φ (traceLadder x k).1.2 = (traceLadder (φ x) k).1.2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [traceLadder.eq_1 x k, traceLadder.eq_1 (φ x) k]
    split
    · simp [map_ofNat]
    split
    · simp [traceSquare, map_ofNat]
    have hh := ih (k / 2) (by omega)
    dsimp only
    split <;> simp [traceSquare, hh.1, hh.2, map_ofNat]

/-- Reduce before or after evaluating a higher harmonic. -/
theorem traceFast_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : R) (k : ℕ) : φ (traceFast x k) = traceFast (φ x) k :=
  (traceLadder_map φ x k).1

/-- Composing harmonic indices multiplies them. -/
theorem traceFast_comp {K : Type*} [Field K] [IsAlgClosed K] (x : K) (m k : ℕ) :
    traceFast (traceFast x m) k = traceFast x (m * k) := by
  obtain ⟨z, hz, rfl⟩ := gaussianPair_exists x
  rw [traceFast_pair hz, traceFast_pair (pow_ne_zero _ hz), traceFast_pair hz, pow_mul]

/-- One square initializes the first bit, then two products per remaining bit. -/
theorem traceFastProducts_eq {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    traceFastProducts x k = if k = 0 then 0 else 2 * k.log2 + 1 := by
  unfold traceFastProducts
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [traceLadder]
    split
    · rfl
    split
    · subst k
      rfl
    have hh := ih (k / 2) (by omega)
    rw [if_neg (by omega : k / 2 ≠ 0)] at hh
    rw [Nat.log2_def k, if_pos (by omega : 2 ≤ k)]
    dsimp only
    split <;> dsimp only <;> omega

theorem traceFastProducts_le {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    traceFastProducts x k ≤ 2 * aksBits k := by
  rw [traceFastProducts_eq, aksBits]
  split <;> omega

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceLadder_pair
#print axioms CompactDualSpectrum.traceFast_pair
#print axioms CompactDualSpectrum.traceFast_map
#print axioms CompactDualSpectrum.traceFast_comp
#print axioms CompactDualSpectrum.traceFastProducts_eq
#print axioms CompactDualSpectrum.traceFastProducts_le
