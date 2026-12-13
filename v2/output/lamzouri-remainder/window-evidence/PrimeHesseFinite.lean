import PrimeK3Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Round trips through an intermediate fiber on rational points

The order hypothesis and Hasse inequality are explicit. Any node of a
chain of additive maps can serve as the intermediate group by composing
the preceding and following arrows. The nine-state obstruction even
allows arbitrary arrows when their composite is additive.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- No nonzero additive map from a group killed by three lands in the
rational P-256 group. Primality of the group order is unnecessary. -/
theorem from_three_zero (hc : Nat.card A = nR) (h3 : ∀ y : B, (3 : ℕ) • y = 0)
    (g : B →+ A) : g = 0 := by
  apply AddMonoidHom.ext
  intro y
  apply (k3_three_bijective hc).injective
  change (3 : ℕ) • g y = (3 : ℕ) • (0 : A)
  rw [← map_nsmul, h3, map_zero, smul_zero]

theorem into_three_zero (hc : Nat.card A = nR) (h3 : ∀ y : B, (3 : ℕ) • y = 0)
    (f : A →+ B) : f = 0 := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := (k3_three_bijective hc).surjective x
  exact (map_nsmul f 3 z).trans (h3 _)

private theorem injective_of_prime (hn : nR.Prime) (hc : Nat.card A = nR)
    (f : A →+ B) (hf : f ≠ 0) : Function.Injective f := by
  letI : Fact (Nat.card A).Prime := ⟨by rwa [hc]⟩
  have hk : f.ker = ⊥ := by
    apply f.ker.eq_bot_or_eq_top_of_prime_card.resolve_right
    intro ht
    apply hf
    apply AddMonoidHom.ext
    intro x
    have h : x ∈ f.ker := by rw [ht]; trivial
    exact h
  exact (injective_iff_map_eq_zero f).mpr (fun x hx =>
    AddSubgroup.mem_bot.mp (hk ▸ (show x ∈ f.ker from hx)))

/-- A label from nine states cannot carry a nonzero additive endomorphism
of the rational group, even via arbitrary encoding and decoding maps. -/
theorem nine_states_zero {S : Type*} (hn : nR.Prime) (hc : Nat.card A = nR)
    (hs : Nat.card S = 9) (encode : A → S) (decode : S → A) (u : A →+ A)
    (h : ∀ x, decode (encode x) = u x) : u = 0 := by
  by_contra hu
  haveI : Finite S := Nat.finite_of_card_ne_zero (by rw [hs]; decide)
  have hi : Function.Injective encode := by
    intro x y hxy
    apply injective_of_prime hn hc u hu
    rw [← h, ← h, hxy]
  have hle := Nat.card_le_card_of_injective encode hi
  rw [hs, hc] at hle
  exact (by decide +kernel : 9 < nR).not_ge hle

/-- A surviving point in the composite has order nR and comes from B. -/
theorem round_trip_dvd (hn : nR.Prime) (hc : Nat.card A = nR)
    (f : A →+ B) (g : B →+ A) (hne : g.comp f ≠ 0) :
    nR ∣ Nat.card B := by
  obtain ⟨x,hx⟩ : ∃ x, g (f x) ≠ 0 := by
    by_contra! h
    exact hne (AddMonoidHom.ext h)
  have hd := addOrderOf_dvd_natCard (g (f x))
  rw [hc] at hd
  have ho := (hn.eq_one_or_self_of_dvd _ hd).resolve_left
    (mt AddMonoid.addOrderOf_eq_one_iff.mp hx)
  rw [← ho]
  exact (addOrderOf_map_dvd g (f x)).trans (addOrderOf_dvd_natCard _)

theorem hasse_multiple_eq (m : ℕ)
    (hh : ((m : ℤ) - ((pR : ℤ)+1))^2 ≤ 4*(pR : ℤ))
    (hd : nR ∣ m) : m = nR := by
  have hp : 4*(pR : ℤ) < (2^129:ℤ)^2 := by decide +kernel
  have hu : (pR:ℤ)+1+2^129 < 2*(nR:ℤ) := by decide +kernel
  have hl : 0 < (pR:ℤ)+1-2^129 := by decide +kernel
  have hb := abs_lt.mp (lt_of_pow_lt_pow_left₀ 2
    (by norm_num : (0:ℤ) ≤ 2^129) (by rw [sq_abs]; exact hh.trans_lt hp))
  obtain ⟨k,hk⟩ := hd
  rcases k with _ | k
  · rw [mul_zero] at hk
    omega
  rcases k with _ | k
  · simpa using hk
  · have hmore : nR*2 ≤ m := hk ▸ Nat.mul_le_mul_left nR (by omega)
    omega

/-- Every intermediate rational point group in Hasse's interval has the
same cardinality, and each half of the nonzero round trip is bijective. -/
theorem round_trip_isos (hn : nR.Prime) (hc : Nat.card A = nR)
    (hh : ((Nat.card B : ℤ) - ((pR:ℤ)+1))^2 ≤ 4*(pR:ℤ))
    (f : A →+ B) (g : B →+ A) (hne : g.comp f ≠ 0) :
    Nat.card B = nR ∧ Function.Bijective f ∧ Function.Bijective g := by
  have hb := hasse_multiple_eq _ hh (round_trip_dvd hn hc f g hne)
  haveI : Finite A := Nat.finite_of_card_ne_zero (hc.symm ▸ hn.ne_zero)
  haveI : Finite B := Nat.finite_of_card_ne_zero (hb.symm ▸ hn.ne_zero)
  have hf : f ≠ 0 := by intro h; apply hne; rw [h]; ext; simp
  have hg : g ≠ 0 := by intro h; apply hne; rw [h]; ext; simp
  exact ⟨hb, (Nat.bijective_iff_injective_and_card f).mpr
    ⟨injective_of_prime hn hc f hf, hc.trans hb.symm⟩,
    (Nat.bijective_iff_injective_and_card g).mpr
    ⟨injective_of_prime hn hb g hg, hb.trans hc.symm⟩⟩

/-- The horizontal companion has rational two-torsion and hence even
order. This also covers any other even-order intermediate fiber. -/
theorem even_fiber_zero (hn : nR.Prime) (hc : Nat.card A = nR)
    (hh : ((Nat.card B : ℤ) - ((pR:ℤ)+1))^2 ≤ 4*(pR:ℤ))
    (he : Even (Nat.card B)) (f : A →+ B) (g : B →+ A) : g.comp f = 0 := by
  by_contra hne
  have hb := (round_trip_isos hn hc hh f g hne).1
  rw [hb] at he
  have hodd : nR % 2 = 1 := by decide +kernel
  obtain ⟨k,hk⟩ := he
  omega

end CompactDualSpectrum.GridComparison.P256.Hesse

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.from_three_zero
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.into_three_zero
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.nine_states_zero
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.round_trip_dvd
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.hasse_multiple_eq
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.round_trip_isos
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.even_fiber_zero
