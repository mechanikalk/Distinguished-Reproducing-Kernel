import PrimeReducedCollision
import PrimeInverseShifts
import PrimeReciprocalSet
import PrimeDigitProducts

/-!
The p and n/p exponents give a smaller collision bound. The paired Fourier
phases supply reciprocal linear factors. Digits 0 through 3 let us use
multiplicities, with at least half the digit vectors below the degree cutoff.
-/

namespace CompactDualSpectrum

def pairedCheckCount (L r : ℕ) : ℕ := (L * r.totient.sqrt + 2) / 4 + 1

/-- The number of characters visited by q and p is the same as the number
visited by n and p. A short collision cannot accommodate all digit products. -/
theorem paired_orbit_contradiction {n p q r L : ℕ}
    (hn : 1 < n) (hL : n < 2 ^ L) (h6 : 6 ≤ L)
    (hp : p.Prime) (hnq : n = p * q) (hpow : ¬ ∃ k : ℕ, n = p ^ k)
    (hr : 1 < r) (hc : n.Coprime r)
    (hord : ∀ k : ℕ, 0 < k → k ≤ (L - 1) ^ 2 → ¬ r ∣ n ^ k - 1)
    (hsp : pairedCheckCount L r ^ 2 < p)
    (hshifts : ∀ a : ℕ, 1 ≤ a → a ≤ pairedCheckCount L r → cyclicShiftLaw n r a)
    {K : Type*} [Field K] [CharP K p] {ζ : K} (hζ : IsPrimitiveRoot ζ r) :
    False := by
  classical
  haveI : NeZero r := ⟨by omega⟩
  let T := (primePowerOrbit n p r).ncard
  have hT : (L - 1) ^ 2 < T := lt_primePowerOrbit_ncard hn hr hc hord
  have hU : T ≤ r.totient := orbit_le_totient hr ⟨q, hnq⟩ hc
  obtain ⟨hdeg, hbig, hsize⟩ := quarter_budget hn hL h6 hT hU
  obtain ⟨A, hA, hm⟩ := reciprocal_shift_set K (Nat.succ_pos _) hsp
  let k := L * T.sqrt / 2 + 1
  have hk : k ≤ A.card := by rw [hA]; exact hsize
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hk
  have hprop (i j : ℕ) (a : K) (ha : a ∈ B) :
      (ζ + a) ^ (q ^ i * p ^ j) = ζ ^ (q ^ i * p ^ j) + a := by
    obtain ⟨b, hb, hbs, hbn, he⟩ := hm a (hBA ha)
    have h := reduced_shift_orbit hr hp hnq hshifts hζ.pow_eq_one hb hbs hbn i j
    rcases he with rfl | rfl
    · exact h.1
    · exact h.2
  let f (i : ZMod r) := ζ ^ i.val
  have hinj : Function.Injective f := fun x y h ↦
    ZMod.val_injective r (hζ.pow_inj x.val_lt y.val_lt h)
  have hcast (m : ℕ) : f (m : ZMod r) = ζ ^ m := by
    unfold f
    rw [ZMod.val_natCast]
    exact (pow_eq_pow_mod m hζ.pow_eq_one).symm
  let S := (primePowerOrbit q p r).toFinset.image f
  have hS : S.card = T := by
    unfold S T
    rw [Finset.card_image_of_injective _ hinj, ← Set.ncard_eq_toFinset_card',
      reduced_orbit_eq hnq hr hc]
  have hpoints : ∀ w ∈ S, ∃ m : ℕ, ∀ a ∈ B, (ζ + a) ^ m = w + a := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨⟨j, l⟩, rfl⟩ := Set.mem_toFinset.mp hi
    exact ⟨q ^ j * p ^ l, fun a ha ↦ (hprop j l a ha).trans
      (congrArg (· + a) (hcast _).symm)⟩
  obtain ⟨u, v, huv, hv, he, ⟨i, j, hu⟩, ⟨a, b, hv'⟩⟩ :=
    reduced_collision hp hnq hpow hr hc
  have heval : ζ ^ u = ζ ^ v := by rw [← hcast, ← hcast v, he]
  have hcol (x : K) (hx : x ∈ B) : (ζ + x) ^ u = (ζ + x) ^ v := by
    rw [hu, hv'] at heval ⊢
    rw [hprop i j x hx, hprop a b x hx, heval]
  have hbound := digit_products_bound (show 3 * B.card < 2 * S.card by
    rw [hB, hS]; exact hdeg) huv hcol hpoints
  rw [hB] at hbound
  exact hbig.not_ge (hbound.trans (Nat.mul_le_mul_left 2 hv))

/-- A small-factor guard through the square of the number of shifts prevents
collisions between the original and reciprocal factors. -/
theorem prime_iff_paired_shifts {n r L : ℕ} (hn : 1 < n) (hL : n < 2 ^ L) (h6 : 6 ≤ L)
    (hr : 1 < r) (hc : n.Coprime r)
    (hord : ∀ k : ℕ, 0 < k → k ≤ (L - 1) ^ 2 → ¬ r ∣ n ^ k - 1)
    (hsmall : ∀ d : ℕ, 2 ≤ d → d ≤ max r (pairedCheckCount L r ^ 2) → ¬ d ∣ n)
    (hfree : ∀ p : ℕ, p.Prime → p < n → ¬ ∃ k : ℕ, n = p ^ k) :
    n.Prime ↔ ∀ a : ℕ, 1 ≤ a → a ≤ pairedCheckCount L r → cyclicShiftLaw n r a := by
  refine ⟨fun hp a _ _ ↦ cyclicShiftLaw_of_prime hp r a, fun hshifts ↦ ?_⟩
  by_contra hcomp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have hd : p ∣ n := Nat.minFac_dvd n
  have hpr : max r (pairedCheckCount L r ^ 2) < p :=
    lt_of_not_ge (fun h ↦ hsmall p hp.two_le h hd)
  have hpow := hfree p hp ((Nat.not_prime_iff_minFac_lt hn).mp hcomp)
  obtain ⟨q, hnq⟩ := hd
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (r : ZMod p) := ⟨by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) ((le_max_left _ _).trans_lt hpr)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod p)) r
  exact paired_orbit_contradiction hn hL h6 hp hnq hpow hr hc hord
    ((le_max_right _ _).trans_lt hpr) hshifts hζ

end CompactDualSpectrum

#print axioms CompactDualSpectrum.paired_orbit_contradiction
#print axioms CompactDualSpectrum.prime_iff_paired_shifts
