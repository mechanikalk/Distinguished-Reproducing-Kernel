import PrimePeriodRotation
import PrimePeriodOrbit
import PrimePeriodReference

/-!
# A shorter final step for Lenstra–Pomerance pseudofields

The shift at zero is already part of the pseudofield data. For a prime,
all other shifts follow by Frobenius. For a composite, specialize at a
prime divisor and use the separated rotation and the short collision.
-/

namespace CompactDualSpectrum

namespace PeriodData

variable {A : Type} [CommRing A] [Fintype A] {n d : ℕ} (D : PeriodData A n d)

def shift (a : ℕ) : Prop := (D.α + a) ^ n = D.σ D.α + a

theorem shift_zero : D.shift 0 := by simp [shift, D.power]

theorem shift_prime [CharP A n] (hp : n.Prime) (a : ℕ) : D.shift a := by
  haveI : Fact n.Prime := ⟨hp⟩
  unfold shift
  rw [D.power]
  change frobenius A n (D.α + a) = frobenius A n D.α + a
  rw [map_add, map_natCast]

/-- A direct variant of Proposition 2.8. The shortened batch forces a
power of the chosen prime divisor p. -/
theorem power_of_short_batch [CharP A n] (hn : 1 < n) (h32 : 32 ≤ aksBits n)
    (hd : (aksBits n - 1) ^ 2 < 3 * d)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hsmall : d < p)
    (hs : ∀ a : ℕ, 1 ≤ a → a < periodChecks (aksBits n) d → D.shift a) :
    ∃ k : ℕ, n = p ^ k := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨K, hK, hchar, ⟨f⟩⟩ := exists_period_residue (A := A) hn hp hpn
  obtain ⟨t, hf⟩ := D.frobenius_rotation hp f
  obtain ⟨q, he⟩ := hpn
  by_contra hpow
  refine period_orbit_contradiction hn h32 hd hp he hpow hsmall
    (D.point f) (D.point_inj f) t hf ?_
  intro a ha
  apply D.point_law
  rcases Nat.eq_zero_or_pos a with rfl | h
  · exact D.shift_zero
  · exact hs a h ha

/-- Exact primality criterion after the power and trial-division steps.
Only positive shifts strictly below periodChecks must be computed. -/
theorem prime_iff_short_batch [CharP A n] (hn : 1 < n) (h32 : 32 ≤ aksBits n)
    (hd : (aksBits n - 1) ^ 2 < 3 * d)
    (hfree : aksPowerFree n = true)
    (hsmall : ∀ x : ℕ, 2 ≤ x → x ≤ d → ¬ x ∣ n) :
    n.Prime ↔ ∀ a : ℕ, 1 ≤ a → a < periodChecks (aksBits n) d → D.shift a := by
  refine ⟨fun hp a _ _ => D.shift_prime hp a, fun h => ?_⟩
  by_contra hc
  have hp := Nat.minFac_prime hn.ne'
  have hm := Nat.minFac_dvd n
  have hmin : d < n.minFac := lt_of_not_ge (fun hx => hsmall _ hp.two_le hx hm)
  exact aksPowerFree_not_pow hp ((Nat.not_prime_iff_minFac_lt hn).mp hc) hfree
    (D.power_of_short_batch hn h32 hd hp hm hmin h)

end PeriodData

end CompactDualSpectrum

#print axioms CompactDualSpectrum.PeriodData.shift_prime
#print axioms CompactDualSpectrum.PeriodData.power_of_short_batch
#print axioms CompactDualSpectrum.PeriodData.prime_iff_short_batch
