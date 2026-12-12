import PrimeOrbitCollision
import PrimeOrbitProducts
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
An AKS counting contradiction. A collision in the residue orbit gives a small
exponent. Products of distinct shifts force that exponent to be larger than
the collision bound, using the order hypothesis to compare the two estimates.
-/

namespace CompactDualSpectrum

/-- For `s = ⌊√T⌋ ≥ 2L + 1`, the exponent difference is at least `s - 1`. -/
private theorem collision_bound_lt_product_count {n L T : ℕ}
    (hn : 1 < n) (hL : n ≤ 2 ^ L) (hT : (2 * L + 1) ^ 2 ≤ T) :
    n ^ (2 * T.sqrt) < 2 ^ (T - 1) := by
  have hpos : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hL
    exact hn.not_ge hL
  have hs := Nat.le_sqrt'.mpr hT
  have hsq := (Nat.mul_le_mul_right T.sqrt hs).trans (Nat.sqrt_le T)
  rw [Nat.add_mul, one_mul, mul_comm 2 L, mul_assoc] at hsq
  calc
    n ^ (2 * T.sqrt) ≤ (2 ^ L) ^ (2 * T.sqrt) := Nat.pow_le_pow_left hL _
    _ < _ := by
      rw [← pow_mul]
      exact pow_lt_pow_right₀ (by decide) (by omega)

/-- A composite non-power cannot obey the propagated identities on `r`
distinct shifts at a primitive `r`th root when the order bound holds. -/
theorem orbit_contradiction {n p r L : ℕ} (hn : 1 < n) (hL : n ≤ 2 ^ L)
    (hp : p.Prime) (hpn : p ∣ n) (hpow : ¬ ∃ k : ℕ, n = p ^ k)
    (hr : 1 < r) (hcop : n.Coprime r)
    (hord : ∀ k : ℕ, 0 < k → k ≤ (2 * L + 1) ^ 2 → ¬ r ∣ n ^ k - 1)
    {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ r)
    (A : Finset K) (hA : A.card = r)
    (hprop : ∀ i j : ℕ, ∀ a ∈ A, (ζ + a) ^ (n ^ i * p ^ j) = ζ ^ (n ^ i * p ^ j) + a) :
    False := by
  classical
  haveI : NeZero r := ⟨by omega⟩
  let T := (primePowerOrbit n p r).ncard
  have hT : (2 * L + 1) ^ 2 < T := lt_primePowerOrbit_ncard hn hr hcop hord
  have hTr : T ≤ r := by
    have h := (primePowerOrbit n p r).ncard_le_card
    rwa [Nat.card_eq_fintype_card, ZMod.card] at h
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (show T - 1 ≤ A.card by omega)
  let f (k : ZMod r) := ζ ^ k.val
  have hf : Function.Injective f := fun x y h ↦
    ZMod.val_injective r (hζ.pow_inj x.val_lt y.val_lt h)
  have hf_cast (m : ℕ) : f (m : ZMod r) = ζ ^ m := by
    unfold f
    rw [ZMod.val_natCast]
    exact (pow_eq_pow_mod m hζ.pow_eq_one).symm
  let S := (primePowerOrbit n p r).toFinset.image f
  have hS : S.card = T := by
    unfold S T
    rw [Finset.card_image_of_injective _ hf, ← Set.ncard_eq_toFinset_card']
  have hpoints : ∀ w ∈ S, ∃ m : ℕ, ∀ a ∈ B, (ζ + a) ^ m = w + a := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨⟨i, j⟩, rfl⟩ := Set.mem_toFinset.mp hk
    exact ⟨n ^ i * p ^ j, fun a ha ↦ (hprop i j a (hBA ha)).trans
      (congrArg (· + a) (hf_cast _).symm)⟩
  obtain ⟨u, v, huv, hv, he, ⟨i, j, hu⟩, ⟨k, l, hv'⟩⟩ :=
    primePowerOrbit_collision hn hp hpn hpow hr
  have hζeq : ζ ^ u = ζ ^ v := by rw [← hf_cast, ← hf_cast v, he]
  have hcol (a : K) (ha : a ∈ B) : (ζ + a) ^ u = (ζ + a) ^ v := by
    rw [hu, hv'] at hζeq ⊢
    rw [hprop i j a (hBA ha), hprop k l a (hBA ha), hζeq]
  have hbound := orbit_products_bound (show B.card < S.card by omega) huv hcol hpoints
  rw [hB] at hbound
  exact (collision_bound_lt_product_count hn hL hT.le).not_ge (hbound.trans hv)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.orbit_contradiction
