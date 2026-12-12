import PrimeOrbitContradiction
import PrimeCyclicCharacters

/-!
The soundness step of a finite-character AKS variant. The prime divisor
is used to construct a field only inside a proof by contradiction.
The executable routine never requires an oracle for this divisor.
-/

namespace CompactDualSpectrum

/-- In a field of characteristic p > r, the first r shifts remain distinct. -/
private theorem first_shifts_card {K : Type*} [Field K] [DecidableEq K]
    {r p : ℕ} [CharP K p] (hpr : r < p) :
    ((Finset.range r).image (fun a : ℕ ↦ (a : K))).card = r := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj he
  exact CharP.natCast_injOn_Iio K p ((Finset.mem_range.mp hi).trans hpr)
    ((Finset.mem_range.mp hj).trans hpr) he

/-- For any prime factor larger than r, passing the r polynomial identities
forces the candidate to be a pure power of that prime. -/
theorem power_of_cyclic_shifts {n r L p : ℕ} (hn : 1 < n) (hL : n ≤ 2 ^ L)
    (hr : 1 < r) (hc : n.Coprime r)
    (hord : ∀ k : ℕ, 0 < k → k ≤ (2 * L + 1) ^ 2 → ¬ r ∣ n ^ k - 1)
    (hp : p.Prime) (hpn : p ∣ n) (hpr : r < p)
    (hshifts : ∀ a < r, cyclicShiftLaw n r a) :
    ∃ k : ℕ, n = p ^ k := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (r : ZMod p) := ⟨by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hpr⟩
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K r
  let A := (Finset.range r).image (fun a : ℕ ↦ (a : K))
  have hA : A.card = r := first_shifts_card hpr
  by_contra hpow
  apply orbit_contradiction hn hL hp hpn hpow hr hc hord hζ A hA
  intro i j c hc
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
  exact cyclicShiftLaw_orbit hr hp hpn (hshifts a (Finset.mem_range.mp ha)) ζ hζ.pow_eq_one i j

/-- A trial division guard through r plus a perfect-power guard converts
the prime-power conclusion into a deterministic primality criterion. -/
theorem prime_iff_cyclic_shifts {n r L : ℕ} (hn : 1 < n) (hL : n ≤ 2 ^ L)
    (hr : 1 < r) (hsmall : ∀ d : ℕ, 2 ≤ d → d ≤ r → ¬ d ∣ n)
    (hord : ∀ k : ℕ, 0 < k → k ≤ (2 * L + 1) ^ 2 → ¬ r ∣ n ^ k - 1)
    (hfree : ∀ p : ℕ, p.Prime → p < n → ¬ ∃ k : ℕ, n = p ^ k) :
    n.Prime ↔ ∀ a < r, cyclicShiftLaw n r a := by
  refine ⟨fun hp a _ ↦ cyclicShiftLaw_of_prime hp r a, fun he ↦ ?_⟩
  by_contra hcomp
  have hp := Nat.minFac_prime hn.ne'
  have hd := Nat.minFac_dvd n
  have hpr : r < n.minFac := lt_of_not_ge (fun h ↦ hsmall _ hp.two_le h hd)
  have hc := Nat.coprime_of_lt_minFac (by omega : r ≠ 0) hpr
  exact hfree _ hp ((Nat.not_prime_iff_minFac_lt hn).mp hcomp)
    (power_of_cyclic_shifts hn hL hr hc hord hp hd hpr he)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.power_of_cyclic_shifts
#print axioms CompactDualSpectrum.prime_iff_cyclic_shifts
